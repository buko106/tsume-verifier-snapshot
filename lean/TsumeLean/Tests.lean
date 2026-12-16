import TsumeLean.Sfen

/-!
# ルール仕様の試験

Rust 側(`src/shogi.rs` のテスト)と同じ値になることを確かめます。
深い perft(初期局面 5 手 19,861,490、祭り局面 3 手 4,809,015)は時間がかかるので、
`tsume-check perft` で手元で確かめます(`lean/README.md`)。
-/

namespace Shogi.Tests

def startpos := sfen! "lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b -"
def matsuri := sfen! "l6nl/5+P1gk/2np1S3/p1p4Pp/3P2Sp1/1PPb2P1P/P5GS1/R8/LN4bKL w RGgsn5p"

example : startpos.perft 1 = 30 := by native_decide
example : startpos.perft 2 = 900 := by native_decide
example : startpos.perft 3 = 25470 := by native_decide
example : matsuri.perft 1 = 207 := by native_decide
example : matsuri.perft 2 = 28684 := by native_decide

/-- SFEN の往復。 -/
example : startpos.toSfen = "lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b -" := by
  native_decide
example : matsuri.toSfen = "l6nl/5+P1gk/2np1S3/p1p4Pp/3P2Sp1/1PPb2P1P/P5GS1/R8/LN4bKL w RGgsn5p" := by
  native_decide

def usis (p : Position) : List String := p.legalMoves.map Move.usi

/-- 打ち歩詰め: 1b への歩打ちは詰みになるので打てない。 -/
example : "P*1b" ∉ usis (sfen! "7lk/9/7GG/9/9/9/9/9/9 b P") := by native_decide
/-- 金が 1d なら 1b の歩は玉で取れるので打てる。 -/
example : "P*1b" ∈ usis (sfen! "7lk/9/9/8G/9/9/9/9/9 b P") := by native_decide

/-- 二歩と行き所のない駒。 -/
example : (usis (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN")).all (fun m => !m.startsWith "P*5") := by
  native_decide
example : "P*1a" ∉ usis (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") ∧
    "L*1a" ∉ usis (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") ∧
    "N*1b" ∉ usis (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") ∧
    "N*1c" ∈ usis (sfen! "4k4/9/9/9/9/9/4P4/9/4K4 b PLN") := by native_decide

end Shogi.Tests
