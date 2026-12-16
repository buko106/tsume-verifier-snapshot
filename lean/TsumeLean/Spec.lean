import TsumeLean.Shogi

/-!
# 詰将棋の規約(仕様)

このファイルも**信頼される仕様**です。証明したい主張 `IsCompleteTsume` を、
`Shogi.lean` の合法手だけを使って命題として書きます。チェッカーの実装は
ここを参照せず、`Soundness.lean` で「チェッカーが通れば `IsCompleteTsume`」を証明します。

## 規約 `lean-1`

攻方を `a`(初期局面の手番)とします。

1. **攻方は毎手王手、玉方は任意の合法手。** 打ち歩詰め・二歩・行き所のない駒は
   `legalMoves` の段階で除かれています。
2. **詰み** は、玉方の手番で王手されていて合法手がないこと。
3. **千日手**: `MateWithin` は「`n` 手以内に必ず詰む」を有限の深さで定義します。
   同一局面の繰り返しで逃げ続ける手順は、どの有限の `n` でも詰みにならないので、
   連続王手の千日手は自然に攻方の負け(不詰)になります。履歴を持たないので、
   GHI(手順によって結論が変わる問題)は仕様に現れません。
4. **本手順**(`LineOK`)の各手について:
   - 攻方の手: 王手であること。**別の王手**は次のどちらか。
     - 本手順の残り手数以内では詰まない(攻方最短。本手順より長くしか詰まない別の王手は
       余詰ではない)。
     - **手順前後**(`Transposes`): 本手順より短くは詰まず、その王手から、玉方が最長の応手を
       選び続けて本手順の局面へ、手数を合わせて合流する手順がある。
   - 玉方の手: 合法手であること。**別の応手**は、本手順の残り手数以内で詰む
     (玉方最長。同手数は変同として許す)か、無駄合であること。
   - 最後の局面は詰みで、攻方の持駒は 0(駒余りなし)。
5. **最終手余詰**(規約 `lean-2` だけ。Rust の `poc-2`): 本手順の最後の手の代わりに指して
   すぐ詰む別の王手は余詰としない。
6. **無駄合**(暫定の操作的な定義。Rust の `poc-0` と同じ): 玉の移動でも駒取りでもない
   応手(合駒)で、その合駒を取る王手のあと、本手順の残り手数 + 1 以内で詰むもの。
   つまり「合駒と取りの 2 手を除けば本手順以下」。詰パラの基準との照合は未了です。

Rust の規約 `poc-1`(`docs/cert-format.md`)に対応します。`poc-0` の証拠もそのまま通ります。

**手順前後の定義**: 合流の手順で、玉方の各手は「最長の応手」でなければなりません
(`MergeLongest`: ほかの応手はどれも、その手の後の残り手数以内に詰む)。玉方が弱い応手を
選んだときだけ合流する別の王手は、玉方の最善の応手に対しては別の手順で詰むので、
手順前後とは認めません(余詰の判定は玉方の最善の応手に対して行う、という慣習に合わせる)。
本手順の局面は、本手順の残り手数で詰むものとして数えます(`MateWithinM`)。本手順の合駒は
無駄合を含めて手数に数えないことがあるので、`MateWithin` ではなく本手順の手数を使います。
Rust の `poc-1` の「証拠の詰みの証明で、玉方が最長の応手を選び続けると本手順の局面に着く」は、
この定義を満たすことの証拠になっています(証明の手数は上界なので、上界で最長なら真にも最長以下)。
-/

namespace Tsume
open Shogi

/-- 規約の選択肢。`lean-1` が基本で、`lean-2` は最終手余詰を許す。 -/
structure Rules where
  /-- 最終手余詰を許す: 本手順の最後の手の代わりに指してすぐ詰む王手は余詰としない
  (詰将棋の慣習。傷として扱う)。 -/
  lastMoveMate : Bool
deriving DecidableEq, Repr

def Rules.lean1 : Rules := { lastMoveMate := false }
def Rules.lean2 : Rules := { lastMoveMate := true }

/-- 詰み: 手番側が王手されていて合法手がない。 -/
def Mated (p : Position) : Prop :=
  p.inCheck p.side = true ∧ p.legalMoves = []

/-- 攻方 `a` が `n` 手以内に必ず詰ませられる(玉方がどう応じても)。 -/
def MateWithin (a : Color) : Nat → Position → Prop
  | 0, p => p.side ≠ a ∧ Mated p
  | n + 1, p =>
    MateWithin a 0 p ∨
    (p.side = a ∧ ∃ m ∈ p.checks, MateWithin a n (p.play m)) ∨
    (p.side ≠ a ∧ p.inCheck p.side = true ∧ ∀ r ∈ p.legalMoves, MateWithin a n (p.play r))

/-- 合駒: 玉の移動でも駒取りでもない手。 -/
def IsInterposition (p : Position) (r : Move) : Prop :=
  (p.pieceAt r.dst).isNone = true ∧
  match r with
  | .drop _ _ => True
  | .normal s _ _ => (p.pieceAt s).map Piece.kind ≠ some .king

/-- 無駄合(暫定定義): 合駒 `r` を取る王手 `c` のあと、`k + 1` 手以内に詰む。
`k` は本手順でこの応手の後に残る手数。 -/
def Futile (a : Color) (k : Nat) (p : Position) (r : Move) : Prop :=
  IsInterposition p r ∧
  ∃ c ∈ (p.play r).checks, c.dst = r.dst ∧ MateWithin a (k + 1) ((p.play r).play c)

/-- 本手順の局面の列 `P_0, …, P_n`(`P_0` が初形)。 -/
def mainPositions : Position → List Move → List Position
  | p, [] => [p]
  | p, m :: ms => p :: mainPositions (p.play m) ms

/-- `p` が本手順の局面 `P_j` で、本手順の残り手数が `n` 以下。 -/
def OnMain (main : List Position) (n : Nat) (p : Position) : Prop :=
  ∃ j, j < main.length ∧ main.getD j default = p ∧ main.length - 1 - j ≤ n

/-- `MateWithin` と同じだが、本手順の局面は本手順の残り手数で詰むものとして数える。 -/
def MateWithinM (a : Color) (main : List Position) : Nat → Position → Prop
  | 0, p => OnMain main 0 p ∨ (p.side ≠ a ∧ Mated p)
  | n + 1, p =>
    OnMain main (n + 1) p ∨ MateWithinM a main 0 p ∨
    (p.side = a ∧ ∃ m ∈ p.checks, MateWithinM a main n (p.play m)) ∨
    (p.side ≠ a ∧ p.inCheck p.side = true ∧ ∀ r ∈ p.legalMoves, MateWithinM a main n (p.play r))

/-- `p` から手順 `ms` で `q` に着き、玉方の手はどれも最長の応手。`d` は `p` からの残り手数
(合流までの手数 + 合流先からの本手順の残り)。玉方の手番では、選んだ応手以外のどの応手も
`d - 1` 手以内に詰む(本手順の局面は本手順の手数で数える)。 -/
def MergeLongest (a : Color) (main : List Position) : Nat → Position → List Move → Position → Prop
  | _, p, [], q => p = q
  | d, p, m :: ms, q =>
    (if p.side = a then m ∈ p.checks
     else m ∈ p.legalMoves ∧ ∀ r ∈ p.legalMoves, r ≠ m → MateWithinM a main (d - 1) (p.play r))
    ∧ MergeLongest a main (d - 1) (p.play m) ms q

/-- 手順前後: 別の王手の後の局面 `q` から、本手順の残り `k` 手より短くは詰まず、
玉方が最長の応手を選び続けて本手順の局面 `P_j` へ合流する手順があって、
合流までの手数と `P_j` からの残りの和が `k`。 -/
def Transposes (a : Color) (main : List Position) (k : Nat) (q : Position) : Prop :=
  ¬ MateWithin a (k - 1) q ∧
  ∃ ms j, j < main.length ∧ MergeLongest a main k q ms (main.getD j default) ∧
    ms.length + (main.length - 1 - j) = k

/-- 局面 `p` からの手順 `line` が、攻方 `a` の本手順として正しい。
`main` は全体の本手順の局面の列(手順前後の合流先)。 -/
def LineOK (R : Rules) (a : Color) (main : List Position) : Position → List Move → Prop
  | p, [] => p.side ≠ a ∧ Mated p ∧ p.handCount a = 0
  | p, m :: rest =>
    (if p.side = a then
      m ∈ p.checks ∧
      ∀ c ∈ p.checks, c ≠ m →
        ¬ MateWithin a rest.length (p.play c) ∨ Transposes a main rest.length (p.play c) ∨
        (R.lastMoveMate = true ∧ rest = [] ∧ Mated (p.play c))
    else
      m ∈ p.legalMoves ∧
      ∀ r ∈ p.legalMoves, r ≠ m → MateWithin a rest.length (p.play r) ∨ Futile a rest.length p r)
    ∧ LineOK R a main (p.play m) rest

/-- **主定理の形**: 初期局面 `start` から本手順 `line` が完全作である(規約 `R`、既定は `lean-1`)。
攻方は初期局面の手番の側。手数は `line.length`。 -/
def IsCompleteTsume (start : Position) (line : List Move) (R : Rules := Rules.lean1) : Prop :=
  LineOK R start.side (mainPositions start line) start line

end Tsume
