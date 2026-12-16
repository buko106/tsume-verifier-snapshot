# tsume-verifier

超長手数の詰将棋が**完全作であること**を検証し、その**証拠(certificate)**を出力する検証器です。
証拠は探索をしない独立のチェッカーで検査でき、さらに健全性を証明した **Lean 4 のチェッカー**でも検査できます。

汎用の詰将棋ソルバーのように「詰むかどうか」を探すのではなく、**本手順が与えられたとき**に次を確かめます。

- 本手順が正しいこと(攻方は毎手王手、最後は詰み、詰め上がりで攻方の持駒が 0)
- 余詰がないこと(攻方の各局面で、本手順以外の**すべての王手**が詰まない、または規約上の例外に当たる)
- 玉方が最長であること(玉方の各局面で、本手順以外の**すべての応手**が本手順以下の手数で詰む)

伊藤看寿「寿」(611 手)と橋本孝治「ミクロコスモス」(1525 手)を、どちらも完全作と確認し、証拠を Lean で検査済みです。

## 必要なもの

| 用途 | 必要なもの |
|---|---|
| 検証器(必須) | Rust 1.85 以降(edition 2024)。[rustup](https://rustup.rs/) で入れるのが簡単です |
| Lean での証拠の検査(任意) | [elan](https://github.com/leanprover/elan)。Lean 本体(4.36.0)は `lean/lean-toolchain` に従って自動で入ります。Mathlib は使いません |
| 端から端までの試験(任意) | bash、`jq` |

## はじめかた

```sh
git clone https://github.com/buko106/tsume-verifier-snapshot.git tsume-verifier
cd tsume-verifier
cargo build --release
```

実行ファイルは `target/release/tsume_verifier` にできます。以下では `B=target/release/tsume_verifier` とします。

### 3 手詰で動かしてみる

```sh
B=target/release/tsume_verifier
$B verify problems/p3.tsume --cert p3.cert.json   # 検証して証拠を書き出す
$B check-cert p3.cert.json                       # 証拠だけを独立に検査する
```

出力:

```text
作品: 3手詰(動作確認用の自作)
初形: 7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p
手数: 3
  [警告] 2 手目: 変同の可能性: 2a2b でも本手順と同じ残り 2 手で詰む(駒余りの判定は未実装)
判定: 完全(証拠あり)(探索 710 ノード, 0.01 秒)
証拠: p3.cert.json

証拠は正しい: 3 手詰・完全(規約 poc-1)
  別の王手 12 個(不詰の証拠 164 局面、攻方最短 0、手順前後 0、最終手余詰 0)、別の応手 1 個(うち無駄合 0)、0.00 秒
```

### 同梱の作品

| ファイル | 作品 | 手数 | `verify` の目安 |
|---|---|---|---|
| `problems/p3.tsume` | 動作確認用の自作 | 3 | 一瞬 |
| `tests/e2e/problems/zukou-042.tsume` | 将棋図巧 第42番 | 27 | 20 秒ほど |
| `problems/ladder/*.tsume` | 将棋図巧・将棋無双の長編 23 作 | 25〜261 | 数分〜30 分([一覧](problems/ladder/README.md)) |
| `problems/kotobuki.kif` | 伊藤看寿「寿」(将棋図巧 第100番) | 611 | 4 コアで 5 分ほど。最大メモリ約 5GB、証拠 129MB |
| `problems/microcosmos.tsume` | 橋本孝治「ミクロコスモス」 | 1525 | 10 コアで 40 分ほど。最大メモリ約 12GB、証拠 1.1GB |

```sh
$B verify problems/kotobuki.kif --cert kotobuki.cert.json
$B check-cert kotobuki.cert.json
```

時間はコア数とマシンで大きく変わります。`verify` は全コアを使います。使うコア数を絞るときは `RAYON_NUM_THREADS=2` のように指定します。
同じコミットで `verify` すれば、同じ証拠がバイト単位で再現されます(CPU アーキテクチャによらない)。

## コマンド

```text
tsume_verifier verify <問題.tsume | 問題.kif> [--cert <出力.json>] [オプション]
tsume_verifier check-cert <証拠.json>
tsume_verifier convert-cert <入力.json> <出力.json> [--cert-format 1|2]
tsume_verifier replay <問題.tsume | 問題.kif>
tsume_verifier solve <問題.tsume | "SFEN"> [--max N]
tsume_verifier perft "SFEN" <深さ>
```

| コマンド | 内容 |
|---|---|
| `verify` | 本手順が完全作かを検証する。`--cert` を付けると証拠を JSON で書き出す |
| `check-cert` | 証拠を探索なしで検査する。`verify` とは独立したコードで、ここが通れば結論が正しい |
| `convert-cert` | 証拠の形式を変換する(既定の `tsume-cert/2` と、従来の `tsume-cert/1`) |
| `replay` | 本手順を再生し、各手が合法か、最後が詰みかだけを見る(余詰などの検証はしない) |
| `solve` | 最短の詰み手順を探す(短い作品の参考用。既定で 15 手まで) |
| `perft` | 合法手生成の確認用。指定の深さまでの局面数を数える |

`verify` のオプション(大きな作品で「示せなかった」が出るときに調整します):

| オプション | 既定 | 内容 |
|---|---|---|
| `--node-limit N` | 20,000,000 | 別の王手 1 つの不詰を示す df-pn のノード上限 |
| `--retry-factor N` | 5 | 上限に達した王手を、上限を N 倍にしてやり直す |
| `--classify-limit N` | 2,000,000 | 詰む別の王手を「攻方最短」「手順前後」に分類する探索の上限 |
| `--nomate-depth N` | 7 | 不詰の証拠を浅い探索で作るときの深さ |
| `--nomate-cap N` | 100,000 | 1 つの不詰の証拠に入れる局面数の上限 |
| `--checkpoint <file.jsonl>` | なし | 王手ごとの結果を追記する。途中で止まっても、同じ指定で再開すると決着済みの王手を飛ばす |
| `--cert-format 1\|2` | 2 | 証拠の形式。`/2` は局面を番号で共有するので小さい |

環境変数 `TSUME_DEBUG=1` を付けると、進み具合を標準エラーに出します。

### 結果の読み方

- `[誤り]`: 完全作でない理由(余詰、玉方の延命、駒余りなど)。1 つでもあれば「完全とは確認できず」になります。
- `[警告]`: 判定しきれなかったもの(探索の上限、変同の可能性など)。
- `[情報]`: 規約上の例外として認めたもの(攻方最短、手順前後、無駄合など)。
- 終了コード: `0` は完全(`check-cert` では証拠が正しい)、`1` は完全と確認できない(証拠が通らない)、`2` は入力の誤り。

## 問題ファイル

### `.tsume`(SFEN + USI)

```text
title 3手詰
sfen 7kl/9/6P2/9/9/9/9/9/9 b GS
defender_hand rest          # 玉方持駒「残り全部」
moves S*3b 2a1b G*2c        # USI 形式。複数行に分けてよい
```

- `sfen` は攻方の手番(`b`)で書きます。`defender_hand rest` で、盤と攻方の持駒に使われていない駒をすべて玉方の持駒にします。
- `#` 以降はコメントです。

### `.kif`(柿木形式)

BOD の局面図と KIF の指し手を読みます。UTF-8 と Shift_JIS のどちらでも読めます。`problems/kotobuki.kif` が例です。

## Lean 4 での検査

`lean/` に、証拠を検査する Lean 4 のチェッカーと、その健全性の証明があります。
「チェッカーが通れば、Lean で書いた規約の意味で完全作である」(`checkCert_sound`)が定理として証明されており、
使う公理は Lean 標準の 3 つ(`propext`・`Classical.choice`・`Quot.sound`)だけです。

```sh
cd lean
lake build                                       # 仕様・チェッカー・健全性の証明・例題
.lake/build/bin/tsume-check check ../p3.cert.json
lake env lean ../ci/Axioms.lean                  # 使っている公理の確認
```

「寿」の証拠の検査は 1 分半ほどです。「ミクロコスモス」は `/2` 形式(既定)で 9 分・最大メモリ約 9GB、
`/1` 形式だと最大メモリが 28GB 近くになります。
仕様・規約・信頼の範囲の詳細は [lean/README.md](lean/README.md) にあります。

## 試験

```sh
cargo test --release
ci/e2e.sh rust out        # 3手詰・図巧42番の verify と check-cert、誤った作品と改ざんした証拠が落ちること(30 秒ほど)
ci/e2e.sh lean out        # 上で作った証拠を Lean の tsume-check で検査
ci/clauses.sh sync && ci/clauses.sh rust   # 規約の条文ごとの正例・負例で、Rust の判定が期待どおりか
python3 ci/spec-mutants.py                 # Lean の仕様を 1 条ずつ壊して、例集で検出できるか(約 10 分)
```

GitHub Actions(`.github/workflows/ci.yml`)が、これらと `lake build`、公理の検査を回します。

## 仕組み

| ファイル | 役割 | 結論の正しさに関わるか |
|---|---|---|
| `src/shogi.rs` | 局面・合法手生成 | **関わる**(Lean ではルール仕様 `Shogi.lean` に置き換わる) |
| `src/cert.rs` | 証拠の形式と Rust のチェッカー | **関わる**(Lean では健全性を証明したチェッカーに置き換わる) |
| `src/search.rs` | 手数制限つき AND/OR 探索、df-pn | 関わらない(結果は証拠として検査される) |
| `src/verify.rs`, `src/within.rs` | 本手順に沿った検証と証拠の組み立て | 関わらない(同上) |
| `src/problem.rs`, `src/kif.rs` | 入力の読み込み | 入力の解釈のみ |

探索側にどんな最適化を入れても、証拠のチェッカーが通る限り結論は変わりません。

証拠には次が入ります(詳細は [docs/cert-format.md](docs/cert-format.md))。

- **詰みの証明 DAG**: 攻方の王手 1 つと、玉方の**全**合法手からなる AND/OR グラフ。チェッカーは応手の集合が合法手と一致することと手数を確かめます。
- **不詰の証拠**: 玉方手番の局面集合と、各局面で選ぶ応手。集合が「どの王手の後も集合に戻る」形で閉じていれば、攻方は永遠に詰ませられません(連続王手の千日手は攻方の負け)。
- **手数つき不詰**: 「本手順の残りより短くは詰まない」ことの証拠。攻方最短と手順前後に使います。
- **本手順の索引**: 攻方の各局面の別の王手ごとの不詰の証拠と、玉方の各局面の別の応手ごとの詰みの証明。

## 規約

既定の規約は `poc-1` です。

- 攻方は毎手王手、玉方は任意の合法手。連続王手の千日手は攻方の負け。
- 本手順の詰め上がりで攻方の持駒は 0。
- 攻方の別の王手は、不詰か、次のどちらか。
  - **攻方最短**: 本手順より短くは詰まない。
  - **手順前後**: 本手順と同じ手数で、玉方が最長の応手を続けると本手順の局面に合流する。
- 玉方の別の応手は、本手順以下の手数で詰むか、無駄合。
- **無駄合**(暫定の定義): 合駒のうち、その合駒を取る王手の後、合駒と取りの 2 手を除いて本手順以下の手数で詰むもの。

`poc-2` は最終手余詰(本手順の最後の手の代わりに指してすぐ詰む別の王手)を許します。
規約の条文ごとの例は [tests/clauses](tests/clauses/README.md) にあります。

## 制限

- 変同の駒余りの判定、本手順中の無駄合の判定は未実装です(該当しうる箇所は警告として出ます)。
- 無駄合・手順前後の定義は、詰パラなどの慣習的な基準とまだ照合していません。
- 攻方の持駒が多く盤が開けた局面では、不詰を示す df-pn が重くなります(上限に達すると警告になり、完全とは判定しません)。
- 証拠は大きくなります(ミクロコスモスで `/2` 形式でも 286MB)。`*.cert.json` は `.gitignore` に入っています。

## 資料

- [docs/cert-format.md](docs/cert-format.md): 証拠の形式
- [docs/lean-verification-study.md](docs/lean-verification-study.md): Lean による検証の方式の検討
- [docs/spec-validation.md](docs/spec-validation.md): 仕様の妥当性の確かめ方
- [docs/longest-tsume-search-strategy.md](docs/longest-tsume-search-strategy.md): 最長手数の作品探索に向けた方針
- [docs/development-log.md](docs/development-log.md): 寿の検証の経緯
- [docs/microcosmos-plan.md](docs/microcosmos-plan.md): ミクロコスモスの検証の経緯
- `docs/` のそのほかのファイル: 個々の実行記録

検証器が決着できない王手を参考として分類するために、詰将棋エンジン KomoringHeights を使う道具もあります
(`tools/fetch-komoring-heights.sh`、`tools/kh_classify.py`。結果は証拠ではありません)。

## ライセンス

コードと文書は、次のどちらかを選んで利用できます(デュアルライセンス)。

- MIT License([LICENSE-MIT](LICENSE-MIT))
- Apache License 2.0([LICENSE-APACHE](LICENSE-APACHE))

ただし、`problems/` と `tests/` に同梱した既存作品の棋譜・詰将棋(伊藤看寿「寿」、橋本孝治「ミクロコスモス」、
将棋図巧・将棋無双の各作品など)は、それぞれの作者の作品であり、このライセンスの対象外です。
出典は各ファイルの冒頭や [problems/ladder/README.md](problems/ladder/README.md) に記しています。
詰将棋界の慣習に沿って、良識の範囲内で利用してください。
