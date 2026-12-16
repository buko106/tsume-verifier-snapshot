# Lean 4 による証拠チェッカー

Rust の検証器が出す証拠(`tsume-cert/0`・`/1`・`/2`)を Lean 4 で検査し、
**「チェッカーが通れば完全作」を Lean の定理として保証する**部分です。
方針は [docs/lean-verification-study.md](../docs/lean-verification-study.md) の「証拠方式」です。

## 信頼するもの・しないもの

| ファイル | 中身 | 信頼 |
|---|---|---|
| `TsumeLean/Shogi.lean` | 将棋のルール(合法手・王手・打ち歩詰め・二歩・行き所のない駒) | **仕様**(人が読んで確かめる) |
| `TsumeLean/Spec.lean` | 詰将棋の規約 `IsCompleteTsume`(規約 `lean-1`、最終手余詰を許す `lean-2`) | **仕様**(人が読んで確かめる) |
| `TsumeLean/Decide.lean` | 仕様の命題を小さな局面で直接判定する手続き(`Decidable` のインスタンス) | 不要(インスタンス自体が証明) |
| `TsumeLean/Examples/Clauses.lean` | 条文ごとの正例・負例(`tests/clauses`)で `IsCompleteTsume` か `¬ IsCompleteTsume` を証明 | 仕様の妥当性の確認用 |
| `TsumeLean/Sfen.lean` | SFEN・USI の読み書き | 定理の主張に出る初形と本手順の読み込みだけ |
| `TsumeLean/FastMoves.lean` | 速い合法手生成と、仕様と等しいことの証明(`@[csimp]` で差し込む) | 不要(等しいことを証明済み) |
| `TsumeLean/Cert.lean` | 証拠の形式、チェッカー `checkCert`、JSON の読み込み | 不要(健全性を証明済み) |
| `TsumeLean/Soundness.lean` | 健全性定理 `checkCert_sound` | 不要(Lean が確かめる) |
| Rust の検証器・探索 | 証拠を作る | 不要 |

`checkCert_sound` が使う公理は Lean 標準の3つ(`propext`・`Classical.choice`・`Quot.sound`)だけです。
実際の作品に使うときは、チェッカーの評価に `native_decide`(またはコンパイルした
`tsume-check`)を使うので、Lean のコンパイラも信頼に入ります。Lean 本体の `bv_decide` と同じ範囲です。

```lean
theorem checkCert_sound (start : Position) (line : List Move) (c : Cert) (R : Rules)
    (h : checkCert start line c R = true) : IsCompleteTsume start line R
```

## 規約 `lean-1`(`Spec.lean`)

- 攻方は毎手王手、玉方は任意の合法手。詰みは「王手されていて合法手がない」。
- `MateWithin a n p`: `n` 手以内に必ず詰む(有限の深さで定義するので、連続王手の千日手は自然に攻方の負け)。
- 本手順の各手について:
  - 攻方の別の王手は「本手順の残り以内では詰まない」(攻方最短)か「手順前後」。
  - 玉方の別の応手は「本手順の残り以内で詰む」(変同は許す)か「無駄合」(暫定定義)。
  - 詰め上がりで攻方の持駒は 0。
- 規約 `lean-2`(Rust の `poc-2`)は、これに最終手余詰の許容を足したもの: 本手順の最後の手の代わりに
  指してすぐ詰む別の王手は余詰としない。`tsume-check` は証拠の `rules` が `poc-2` のときだけこれを使い、
  結果に規約名を出します。
- 手順前後は Rust の `poc-1` と同じ定義です: より短くは詰まず、玉方が最長の応手を選び続けて
  本手順の局面へ手数を合わせて合流する手順がある(`MergeLongest`)。「最長」は、本手順の局面を
  本手順の残り手数で数えて、ほかのどの応手もそれ以下で詰むこと(`MateWithinM`)。

## 証拠の検査で確かめていること

- 詰みの証明 DAG: 各ノードの局所条件(王手の合法性、玉方の全合法手が揃っていること、手数の減少)。
  手数はチェッカーの外で計算し、チェッカーは「子の手数 + 1 ≤ 親の手数」だけを確かめるので、循環の検査が要りません。
- 不詰(`NoMate`): 閉じた局面集合(最大不動点)。
- 手数つき不詰(`NoMateWithin`): 深さを2ずつ減らして閉じること。本手順の局面を「残り手数より短くは
  詰まない」として参照してよく、その正しさは深さについての帰納法で証明しています(`within_main_sound`)。
- 手順前後: 本手順より短くは詰まないことと、証明 DAG をたどって `Ref`(本手順の局面)へ合流する手順。
  合流の手順の玉方の局面では、ほかの応手がどれも残り手数以内に詰むこと(`Ref` は本手順の手数で数える)。

## 使い方

Lean 4.36.0 を使います(`lean-toolchain`)。Mathlib は使いません。

```sh
cd lean
lake build                                   # 仕様・チェッカー・健全性証明・例題・ルールの試験
.lake/build/bin/tsume-check check ../kotobuki.cert.json
.lake/build/bin/tsume-check perft 5 lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b -
.lake/build/bin/tsume-check moves <SFEN>     # 合法手と王手の一覧
```

- `TsumeLean/Examples/P3.lean`: 3手詰(`problems/p3.tsume`)の定理 `p3_complete : IsCompleteTsume p3Start p3Line`。
  証拠は `certs/p3.json`(Rust が出したもの)。
- `TsumeLean/Examples/Clauses.lean`: 条文ごとの正例・負例 16 局面について、規約 `lean-1`・`lean-2` で
  `IsCompleteTsume` か `¬ IsCompleteTsume` を `native_decide` で証明(32 定理、約 25 秒)。判定は `Decide.lean` が
  仕様をそのまま全探索するもので、証拠も Rust も使いません。`ci/spec-mutants.py` は `Spec.lean` を壊した変異版で
  これが落ちることを確かめます([docs/spec-validation.md](../docs/spec-validation.md))。
- `TsumeLean/Tests.lean`: perft(初期局面 3 手、祭り局面 2 手)、SFEN の往復、打ち歩詰め・二歩・行き所のない駒。
  深い perft は `tsume-check perft` で確かめ済み(初期局面 5 手 19,861,490、祭り局面 3 手 4,809,015。Rust と一致)。
- 「寿」(611手)の証拠(129MB)は `tsume-check` で通りました。最初は16分かかりました([記録](../docs/kotobuki-lean-check-2026-12-15.txt))。
  速い合法手生成(下)を入れて 3分18秒(読み込み10秒、検査3分8秒、3.3GB)になり、
  1手ずつの合法判定と王手の絞り込みを入れて 1分36秒(読み込み10秒、検査1分26秒)になりました([記録](../docs/kotobuki-lean-check-fast-2026-12-15.txt))。

## 速い合法手生成(`FastMoves.lean`)

`Shogi.lean` の合法手生成は仕様なので読みやすさを優先しており、そのまま実行すると遅いです。
`FastMoves.lean` に同じ結果を返す速い版を書き、`legalMoves`・`checks`・`inCheck`・`safeMoves`・
`pseudoMoves`・`kingSquare`・`perft`・`isLegal`・`isCheck` のそれぞれについて「仕様の関数 = 速い版」を定理として証明し、
`@[csimp]` を付けています。`@[csimp]` は、このファイルを読み込んだ後にコンパイルされるコード
(`Cert.lean` のチェッカーや `tsume-check`)の中で、仕様の関数の呼び出しを速い版に置き換えます。

- 定理の主張と証明は仕様の関数のままなので、`checkCert_sound` もその公理も変わりません。
  等式の証明も Lean 標準の3つの公理しか使いません。
- 置き換えは証明された等式によるので、信頼するもの(Lean のコンパイラ)は増えません。
- 工夫: 指した後の局面を作らずに盤面の参照だけを差し替えて利きを調べる。玉の位置は指す前に1回だけ求める。
  方向ごとの利きの道筋を表にする。玉の利き筋に触れない手は指す前の判定を使い回す。二歩は筋ごとの表で調べる。
  王手の一覧は、相手玉の利き筋に触れない手を先に除いてから作る(打つ手は利き筋のマスにだけ作る)。
- チェッカーは「`m` は合法手か」「王手か」を `isLegal`・`isCheck` で尋ねます。定義は仕様の
  `legalMoves.contains m`・`checks.contains m` そのものですが、速い版は全合法手を作らずに
  その1手だけを調べます(不詰の証拠の各局面で、玉方の応手1つを確かめるのに全合法手を作っていたのが重かった)。
- 試験: `TsumeLean/TestsFast.lean`(コンパイルされた速い版で perft・王手・打ち歩詰め・二歩を確かめ、
  `isLegal`・`isCheck` が形の上であり得るすべての指し手について一覧と同じ手を選ぶことを確かめる)。
- `tsume-check check` は読み込みと検査にかかった時間を標準エラーに出します。
- カーネルだけでの評価(`decide +kernel`)は 3手詰でも通りませんでした。本番は `native_decide` かコンパイルした `tsume-check` を使います。
