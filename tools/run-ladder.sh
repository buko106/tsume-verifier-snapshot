#!/usr/bin/env bash
# problems/ladder/ の作品を短い順に verify → check-cert する。結果は ladder-out/ に出る。
# 使い方: tools/run-ladder.sh [作品名...]  (省略時は全部)
set -u
cd "$(dirname "$0")/.."
cargo build --release -q || exit 1
B=${CARGO_TARGET_DIR:-target}/release/tsume_verifier
OUT=ladder-out; mkdir -p "$OUT"
LIST=${*:-zukou-043 zukou-099 musou-030 musou-100 musou-075 zukou-083}
for p in $LIST; do
  s=$(date +%s)
  TSUME_DEBUG=1 "$B" verify "problems/ladder/$p.tsume" --cert "$OUT/$p.cert.json" > "$OUT/$p.log" 2> "$OUT/$p.debug"
  r=$?
  echo "$p verify exit=$r $(( $(date +%s) - s ))秒" | tee -a "$OUT/status"
  if [ -f "$OUT/$p.cert.json" ]; then
    "$B" check-cert "$OUT/$p.cert.json" > "$OUT/$p.check" 2>&1
    echo "$p check-cert exit=$? $(head -1 "$OUT/$p.check")" | tee -a "$OUT/status"
  fi
done
