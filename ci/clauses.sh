#!/usr/bin/env bash
# 規約の条文ごとの正例・負例(tests/clauses/*.tsume)の試験。
#
#   ci/clauses.sh rust   Rust の verify の判定が「# 期待:」の rust 欄と合い、「# rust に含む:」の文字列が出ること
#   ci/clauses.sh sync   lean/TsumeLean/Examples/Clauses.lean に、各例の局面・手順・期待どおりの定理があること
#
# Lean 側の判定そのものは lake build(Clauses.lean の native_decide)が確かめる。
# 例を足すときは .tsume を書き、Clauses.lean に lean1・lean2 の定理を1つずつ足す。
#
# 環境変数: TSUME_VERIFIER  Rust の実行ファイル(既定: ${CARGO_TARGET_DIR:-target}/release/tsume_verifier)
set -uo pipefail
cd "$(dirname "$0")/.."

DIR=tests/clauses
LEAN=lean/TsumeLean/Examples/Clauses.lean
mode=${1:-}
fails=0
pass() { printf '  ok    %s\n' "$1"; }
fail() { printf '  FAIL  %s\n' "$1"; fails=$((fails + 1)); }

# expect_field <ファイル> <lean-1|lean-2|rust>: 「# 期待:」行の値(完全・不完全・skip)
expect_field() { sed -n "s/^# 期待:.*$2 \([^ /]*\).*/\1/p" "$1"; }
field() { sed -n "s/^$2 //p" "$1"; }

case $mode in
rust)
  B=${TSUME_VERIFIER:-${CARGO_TARGET_DIR:-target}/release/tsume_verifier}
  [ -x "$B" ] || { echo "実行ファイルがない: $B(cargo build --release)"; exit 2; }
  tmp=$(mktemp -d)
  for f in "$DIR"/*.tsume; do
    name=$(basename "$f" .tsume)
    want=$(expect_field "$f" rust)
    case $want in
      完全) code=0 ;;
      不完全) code=1 ;;
      skip) printf '  skip  %s(Rust では時間がかかるので Lean だけで見る)\n' "$name"; continue ;;
      *) fail "$name: 「# 期待:」の rust 欄が読めない"; continue ;;
    esac
    s=$(date +%s)
    timeout 120 "$B" verify "$f" --cert "$tmp/$name.json" > "$tmp/$name.log" 2>&1; got=$?
    [ "$got" -eq 0 ] && "$B" check-cert "$tmp/$name.json" >> "$tmp/$name.log" 2>&1
    secs=$(( $(date +%s) - s ))
    ok=1
    [ "$got" -eq "$code" ] || { fail "$name: 終了コード $got(期待 $code = $want)"; ok=0; }
    while IFS= read -r pat; do
      [ -z "$pat" ] && continue
      grep -qF -- "$pat" "$tmp/$name.log" || { fail "$name: 出力に「$pat」がない"; ok=0; }
    done < <(sed -n 's/^# rust に含む: //p' "$f")
    if [ "$ok" = 1 ]; then pass "$name: $want(${secs}秒)"; else sed 's/^/        /' "$tmp/$name.log" | grep -v 変同 | tail -15; fi
  done
  rm -rf "$tmp"
  ;;
sync)
  n=0
  for f in "$DIR"/*.tsume; do
    name=$(basename "$f" .tsume); id=${name//-/_}
    grep -q '^defender_hand sfen' "$f" || fail "$name: defender_hand は sfen にする(Lean の定理と同じ局面を書くため)"
    sfen=$(field "$f" sfen); moves=$(field "$f" moves)
    [ "$(grep -c '^moves ' "$f")" = 1 ] || fail "$name: moves は1行にする"
    for r in 1 2; do
      want=$(expect_field "$f" lean-$r)
      case $want in 完全) neg="" ;; 不完全) neg="¬ " ;; *) fail "$name: lean-$r の期待が読めない"; continue ;; esac
      line="theorem ${id}_lean$r : ${neg}IsCompleteTsume (sfen! \"$sfen\") (usi! \"$moves\") .lean$r := by native_decide"
      if grep -qxF -- "$line" "$LEAN"; then n=$((n + 1)); else fail "$name: $LEAN に次の行がない: $line"; fi
    done
  done
  total=$(grep -c '^theorem ' "$LEAN")
  [ "$total" -eq "$n" ] && pass "Clauses.lean の定理 $total 個が tests/clauses と一致" \
    || fail "Clauses.lean の定理は $total 個、tests/clauses に対応するのは $n 個"
  ;;
*)
  sed -n '2,10p' "$0"; exit 2 ;;
esac

if [ "$fails" -eq 0 ]; then echo "clauses $mode: すべて通った"; else echo "clauses $mode: $fails 件失敗"; exit 1; fi
