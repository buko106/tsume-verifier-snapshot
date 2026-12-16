# 寿より短い長編の検証用セット

出典: [Open Tsume](https://github.com/tokoroten/edo_era_tsume_shogi)(機械可読レコードは CC0)の `web/problems/*.json`。
`sfen` と `solution_usi` をそのまま `.tsume` にした(玉方持駒は「残り全部」)。
同じ出典の図巧100番は `problems/kotobuki.kif` と初形・詰め上がりが一致することを `replay` で確かめた。

| ファイル | 作品 | 手数 | 備考 |
|---|---|---|---|
| zukou-043.tsume | 将棋図巧 第43番 | 85 | 出典の注記: ソルバーの完全解探索で89手(記録85手と不一致) |
| zukou-099.tsume | 将棋図巧 第99番(煙詰) | 117 | |
| musou-030.tsume | 将棋無双 第30番 | 119 | |
| musou-100.tsume | 将棋無双 第100番 | 163 | |
| musou-075.tsume | 将棋無双 第75番 | 225 | |
| zukou-083.tsume | 将棋図巧 第83番 | 261 | |

まとめて回す: `tools/run-ladder.sh`
