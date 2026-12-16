import TsumeLean.Tests
import TsumeLean.FastMoves

/-!
# 速い合法手生成の試験

`FastMoves.lean` の `@[csimp]` により、このファイルの `native_decide` は速い版の
合法手生成を使います。等しいことは証明済みですが、コンパイルされたコードの経路を
実際に通して、`Tests.lean`(仕様の版)と同じ値になることを確かめます。
-/

namespace Shogi.FastTests
open Shogi.Tests

def kotobuki := sfen! "g3p3+r/3lPG3/1s4ppp/1l1B4P/L2b1kPl1/3+p3+R+p/3+p2+s1S/+NP+p1gS3/1g+p2P3 b 4P3n"
def p3 := sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p"

example : startpos.perft 3 = 25470 := by native_decide
example : matsuri.perft 2 = 28684 := by native_decide
/-- 寿の初形(値は仕様の版の `tsume-check` で求めたもの)。 -/
example : kotobuki.perft 2 = 7675 := by native_decide
example : (kotobuki.checks.map Move.usi) = ["2f3f", "2f4f", "2f5f"] := by native_decide
example : (p3.checks.map Move.usi) =
    ["3c3b+", "S*1b", "S*2b", "S*3b", "G*1b", "G*2b", "G*3a", "G*3b"] := by native_decide

def usisF (p : Position) : List String := p.legalMoves.map Move.usi

example : "P*1b" ∉ usisF (sfen! "7lk/9/7GG/9/9/9/9/9/9 b P") := by native_decide
example : "P*1b" ∈ usisF (sfen! "7lk/9/9/8G/9/9/9/9/9 b P") := by native_decide
example : (usisF (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN")).all (fun m => !m.startsWith "P*5") := by
  native_decide
example : "P*1a" ∉ usisF (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") ∧
    "L*1a" ∉ usisF (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") ∧
    "N*1b" ∉ usisF (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") ∧
    "N*1c" ∈ usisF (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") := by native_decide

/-- 形の上ではあり得るすべての指し手(盤上 81×81×成り不成、打つ手 7×81)。 -/
def allMoves : List Move :=
  ((List.range 81).flatMap fun s => (List.range 81).flatMap fun t =>
      [Move.normal s t false, Move.normal s t true]) ++
    Kind.handKinds.flatMap fun k => (List.range 81).map (Move.drop k)

/-- 1手ずつの判定(`isLegal`・`isCheck`)が、全合法手・全王手の一覧と同じ手を選ぶ。 -/
def agrees (p : Position) : Bool :=
  (allMoves.filter p.isLegal).length == p.legalMoves.length &&
    p.legalMoves.all p.isLegal &&
    (allMoves.filter p.isCheck).length == p.checks.length &&
    p.checks.all p.isCheck

example : agrees kotobuki := by native_decide
example : agrees p3 := by native_decide
example : agrees matsuri := by native_decide
example : agrees startpos := by native_decide
example : agrees (sfen! "7lk/9/7GG/9/9/9/9/9/9 b P") := by native_decide
example : agrees (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") := by native_decide

end Shogi.FastTests
