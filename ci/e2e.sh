#!/usr/bin/env bash
# 端から端までの試験: Rust の verify → Rust の check-cert → Lean の tsume-check。
#
#   ci/e2e.sh rust <出力先>   verify と check-cert。証拠と改ざんした証拠を <出力先> に書く
#   ci/e2e.sh lean <出力先>   rust で書いた証拠を Lean の tsume-check で検査する
#
# 環境変数:
#   TSUME_VERIFIER  Rust の実行ファイル(既定: ${CARGO_TARGET_DIR:-target}/release/tsume_verifier)
#   TSUME_CHECK     Lean の実行ファイル(既定: lean/.lake/build/bin/tsume-check)
#
# 作品の一覧は下の GOOD・BAD。作品を足すときは「完全と確かめられるもの」を GOOD に、
# 「誤りとして落ちるべきもの」を BAD に足す。
set -uo pipefail
cd "$(dirname "$0")/.."

# 完全作: 名前 ファイル 手数
GOOD=(
  "p3        problems/p3.tsume                   3"
  "zukou-042 tests/e2e/problems/zukou-042.tsume 27"
)
# 誤り(verify が「完全とは確認できず」で終了コード 1 を返すべきもの)
BAD=(
  tests/e2e/problems/bad-surplus.tsume
  tests/e2e/problems/bad-not-mate.tsume
  tests/e2e/problems/bad-not-check.tsume
)
# 改ざんする元の証拠(別の王手の不詰の証拠を持つもの)
TAMPER_BASE=p3

mode=${1:-}; out=${2:-}
[ -n "$mode" ] && [ -n "$out" ] || { sed -n '2,11p' "$0"; exit 2; }
mkdir -p "$out"

fails=0
pass() { printf '  ok    %s\n' "$1"; }
fail() { printf '  FAIL  %s\n' "$1"; fails=$((fails + 1)); }

# expect <名前> <期待する終了コード> <出力に含まれるべき文字列(空なら見ない)> <コマンド...>
expect() {
  local name=$1 want=$2 pat=$3; shift 3
  local log s got
  log=$(mktemp); s=$(date +%s)
  "$@" > "$log" 2>&1; got=$?
  local secs=$(( $(date +%s) - s ))
  if [ "$got" -eq "$want" ] && { [ -z "$pat" ] || grep -qF -- "$pat" "$log"; }; then
    pass "$name(${secs}秒)"
  else
    fail "$name: 終了コード $got(期待 $want)${pat:+、「$pat」を期待}"
    sed 's/^/        /' "$log" | tail -20
  fi
  rm -f "$log"
}

case $mode in
rust)
  B=${TSUME_VERIFIER:-${CARGO_TARGET_DIR:-target}/release/tsume_verifier}
  [ -x "$B" ] || { echo "実行ファイルがない: $B(cargo build --release)"; exit 2; }
  echo "== 完全作: verify → check-cert"
  for g in "${GOOD[@]}"; do
    read -r name file len <<< "$g"
    expect "$name verify" 0 "判定: 完全" "$B" verify "$file" --cert "$out/$name.cert.json"
    expect "$name check-cert" 0 "証拠は正しい: $len 手詰" "$B" check-cert "$out/$name.cert.json"
  done
  echo "== 従来形式 tsume-cert/1: verify --cert-format 1 → check-cert、convert-cert で /2 に戻す"
  expect "p3 verify(/1)" 0 "判定: 完全" "$B" verify problems/p3.tsume --cert "$out/p3-v1.cert.json" --cert-format 1
  expect "p3 check-cert(/1)" 0 "証拠は正しい: 3 手詰" "$B" check-cert "$out/p3-v1.cert.json"
  grep -q '"format":"tsume-cert/1"' "$out/p3-v1.cert.json" || fail "p3-v1: 形式が tsume-cert/1 でない"
  "$B" convert-cert "$out/p3-v1.cert.json" "$out/p3-conv.cert.json" > /dev/null
  cmp -s "$out/p3-conv.cert.json" "$out/p3.cert.json" && pass "p3 convert-cert(/1 → /2)が verify の出力と同じ" \
    || fail "p3 convert-cert(/1 → /2)が verify の出力と違う"
  echo "== 誤り: verify が落とす"
  for f in "${BAD[@]}"; do
    expect "$(basename "$f" .tsume) verify" 1 "判定: 完全とは確認できず" "$B" verify "$f"
  done
  echo "== 改ざんした証拠: check-cert が落とす"
  base="$out/$TAMPER_BASE.cert.json"
  if [ -f "$base" ]; then
    jq '.main_line[-1] = "G*1c"' "$base" > "$out/tampered-main-line.cert.json"
    jq '.attacker_plies[0].alternatives |= .[:-1]' "$base" > "$out/tampered-missing-alt.cert.json"
    jq '(first(paths(objects | select(.t? == "NoMate")))) as $p
        | setpath($p + ["entries"]; getpath($p + ["entries"])[:-1])' "$base" > "$out/tampered-nomate.cert.json"
    # tsume-cert/2: 親の項目から作る局面の王手を書き換える
    jq '(first(paths(objects | select(.t? == "NoMate" and (.entries | length) >= 2)))) as $p
        | setpath($p + ["entries", 1, 1]; "1a1b")' "$base" > "$out/tampered-nomate-check.cert.json"
    for t in "$out"/tampered-*.cert.json; do
      cmp -s "$t" "$base" && { fail "$(basename "$t"): 改ざんできていない"; continue; }
      expect "$(basename "$t" .cert.json) check-cert" 1 "証拠は通らない" "$B" check-cert "$t"
    done
  else
    fail "改ざんの元の証拠がない: $base"
  fi
  ;;
lean)
  T=${TSUME_CHECK:-lean/.lake/build/bin/tsume-check}
  [ -x "$T" ] || { echo "実行ファイルがない: $T(cd lean && lake build)"; exit 2; }
  echo "== 完全作: Lean の tsume-check"
  for g in "${GOOD[@]}" "p3-v1 - 3"; do
    read -r name file len <<< "$g"
    if [ -f "$out/$name.cert.json" ]; then
      expect "$name tsume-check" 0 "OK: IsCompleteTsume が成り立つ($len 手詰" "$T" check "$out/$name.cert.json"
    else
      fail "$name: 証拠がない($out/$name.cert.json)。先に ci/e2e.sh rust を回す"
    fi
  done
  echo "== 改ざんした証拠: Lean の tsume-check が落とす"
  found=0
  for t in "$out"/tampered-*.cert.json; do
    [ -f "$t" ] || continue
    found=1
    expect "$(basename "$t" .cert.json) tsume-check" 1 "NG: 証拠が通らない" "$T" check "$t"
  done
  [ "$found" = 1 ] || fail "改ざんした証拠がない。先に ci/e2e.sh rust を回す"
  ;;
*)
  sed -n '2,11p' "$0"; exit 2 ;;
esac

if [ "$fails" -eq 0 ]; then echo "e2e $mode: すべて通った"; else echo "e2e $mode: $fails 件失敗"; exit 1; fi
