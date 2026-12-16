#!/usr/bin/env bash
# 詰将棋エンジン KomoringHeights を third-party/ に取得してビルドする。
# 検証器で決着しない王手を「詰む・不詰」に分類する参考として使う(結果は証拠ではない)。
# 使い方: tools/fetch-komoring-heights.sh [TARGET_CPU]   (既定は AVX2。Apple Silicon なら M1)
set -euo pipefail

REPO=https://github.com/komori-n/KomoringHeights.git
COMMIT=f1627f48eb5ea47f60eddf525d3e006a73a6e5cb
TARGET_CPU="${1:-AVX2}"

root="$(cd "$(dirname "$0")/.." && pwd)"
dir="$root/third-party/KomoringHeights"

if [ ! -d "$dir/.git" ]; then
  mkdir -p "$root/third-party"
  git clone --filter=blob:none "$REPO" "$dir"
fi
git -C "$dir" fetch --quiet origin "$COMMIT"
git -C "$dir" checkout --quiet --detach "$COMMIT"

make -C "$dir/source" normal TARGET_CPU="$TARGET_CPU" COMPILER=clang++ -j"$(sysctl -n hw.ncpu 2>/dev/null || nproc)" >/dev/null
echo "$dir/source/KomoringHeights-by-gcc"
