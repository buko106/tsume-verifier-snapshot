/-!
# 将棋のルール(仕様)

このファイルは**信頼される仕様**です。ここに書いた合法手の定義がそのまま
「将棋のルール」の意味になるので、速さより読みやすさを優先しています。

- `partial def` と `@[implemented_by]` は使いません(使うと定義の中身が
  カーネルから見えなくなり、仕様として意味を持たなくなるため)。
  繰り返しは 81 マス・最大 8 歩の有限回で書きます。
- マスの番号は Rust 側(`src/shogi.rs`)と同じく `(筋-1)*9 + (段-1)` です。
  1 段目が後手側、先手は段の小さい方へ進みます。
- 合法手は「擬似合法手のうち、指した後に自玉が王手されていないもの」から
  打ち歩詰めを除いたものです。二歩と行き所のない駒は擬似合法手の段階で除きます。

既知の割り切り(Rust 側と同じ):
- 打ち歩詰めの判定で「相手に逃れる手があるか」を数えるとき、相手の逃れる手が
  さらに打ち歩詰めかどうかは見ません。これが結果を変えるのは、両方の玉が
  盤上にあり、合駒の歩打ちが同時に相手玉を詰ませる局面だけです。攻方に玉の
  ない詰将棋では起きません。
-/

namespace Shogi

inductive Color
  | black  -- 先手
  | white  -- 後手
deriving DecidableEq, Repr, Hashable, Inhabited

def Color.opp : Color → Color
  | .black => .white
  | .white => .black

inductive Kind
  | pawn | lance | knight | silver | gold | bishop | rook | king
  | proPawn | proLance | proKnight | proSilver | horse | dragon
deriving DecidableEq, Repr, Hashable, Inhabited

namespace Kind

def promote? : Kind → Option Kind
  | pawn => some proPawn
  | lance => some proLance
  | knight => some proKnight
  | silver => some proSilver
  | bishop => some horse
  | rook => some dragon
  | _ => none

/-- 成駒を元の駒に戻す(取られて持駒になるときの種類)。 -/
def unpromote : Kind → Kind
  | proPawn => pawn
  | proLance => lance
  | proKnight => knight
  | proSilver => silver
  | horse => bishop
  | dragon => rook
  | k => k

/-- 持駒になれる駒(歩・香・桂・銀・金・角・飛)。 -/
def handKinds : List Kind := [pawn, lance, knight, silver, gold, bishop, rook]

/-- 持駒の添字。持駒になれない駒は 7。 -/
def handIdx : Kind → Nat
  | pawn => 0 | lance => 1 | knight => 2 | silver => 3
  | gold => 4 | bishop => 5 | rook => 6 | _ => 7

end Kind

structure Piece where
  color : Color
  kind : Kind
deriving DecidableEq, Repr, Hashable, Inhabited

/-! ## マス -/

def fileOf (s : Nat) : Int := (s / 9 : Nat) + 1
def rankOf (s : Nat) : Int := (s % 9 : Nat) + 1

/-- 筋 `f`・段 `r` のマス。盤外なら `none`。 -/
def sqOf (f r : Int) : Option Nat :=
  if 1 ≤ f ∧ f ≤ 9 ∧ 1 ≤ r ∧ r ≤ 9 then some ((f - 1) * 9 + (r - 1)).toNat else none

def offset (s : Nat) (d : Int × Int) : Option Nat :=
  sqOf (fileOf s + d.1) (rankOf s + d.2)

/-! ## 駒の動き(先手から見た向き。段が減る方が前) -/

def orient : Color → Int × Int → Int × Int
  | .black, d => d
  | .white, (df, dr) => (-df, -dr)

def orthDirs : List (Int × Int) := [(0, -1), (0, 1), (-1, 0), (1, 0)]
def diagDirs : List (Int × Int) := [(-1, -1), (1, -1), (-1, 1), (1, 1)]
def goldDirs : List (Int × Int) := [(0, -1), (-1, -1), (1, -1), (-1, 0), (1, 0), (0, 1)]
def silverDirs : List (Int × Int) := [(0, -1), (-1, -1), (1, -1), (-1, 1), (1, 1)]
def kingDirs : List (Int × Int) := orthDirs ++ diagDirs
def knightDirs : List (Int × Int) := [(-1, -2), (1, -2)]

/-- 1 マスだけ動ける方向(桂を除く)。 -/
def stepDirs : Kind → List (Int × Int)
  | .pawn => [(0, -1)]
  | .silver => silverDirs
  | .gold | .proPawn | .proLance | .proKnight | .proSilver => goldDirs
  | .king => kingDirs
  | .horse => orthDirs
  | .dragon => diagDirs
  | _ => []

/-- 何マスでも走れる方向。 -/
def slideDirs : Kind → List (Int × Int)
  | .lance => [(0, -1)]
  | .bishop | .horse => diagDirs
  | .rook | .dragon => orthDirs
  | _ => []

/-- 先手から見た段(1 が敵陣の最奥)。 -/
def relRank (c : Color) (s : Nat) : Int :=
  match c with
  | .black => rankOf s
  | .white => 10 - rankOf s

def inZone (c : Color) (s : Nat) : Bool := relRank c s ≤ 3

/-- 行き所のない駒にならないか。 -/
def canStay (c : Color) (k : Kind) (s : Nat) : Bool :=
  match k with
  | .pawn | .lance => relRank c s ≥ 2
  | .knight => relRank c s ≥ 3
  | _ => true

/-! ## 局面 -/

structure Position where
  /-- 81 マス。 -/
  board : Array (Option Piece)
  /-- 持駒の枚数。先手が 0..6、後手が 7..13(`Kind.handIdx` の順)。 -/
  hands : Array Nat
  /-- 手番。 -/
  side : Color
deriving DecidableEq, Repr, Hashable, Inhabited

def handIndex (c : Color) (k : Kind) : Nat :=
  (match c with | .black => 0 | .white => 7) + k.handIdx

namespace Position

def pieceAt (p : Position) (s : Nat) : Option Piece := p.board.getD s none

def hand (p : Position) (c : Color) (k : Kind) : Nat := p.hands.getD (handIndex c k) 0

def handCount (p : Position) (c : Color) : Nat :=
  (Kind.handKinds.map (p.hand c)).sum

def kingSquare (p : Position) (c : Color) : Option Nat :=
  (List.range 81).find? fun s => p.pieceAt s == some ⟨c, .king⟩

/-- `s` から方向 `d` へ進み、最初に駒があるマスとその距離。`fuel` は残りの歩数。 -/
def firstHit (p : Position) (s : Nat) (d : Int × Int) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, dist =>
    match offset s d with
    | none => none
    | some n => if (p.pieceAt n).isSome then some (n, dist + 1) else firstHit p n d fuel (dist + 1)

/-- マス `s` に `by` 側の駒が利いているか。 -/
def attacked (p : Position) (s : Nat) (by_ : Color) : Bool :=
  -- 桂: `by_` の桂が s へ跳べる位置にいるか
  knightDirs.any (fun d =>
    let (df, dr) := orient by_ d
    match offset s (-df, -dr) with
    | some f => p.pieceAt f == some ⟨by_, .knight⟩
    | none => false) ||
  -- 8 方向に s から外へたどり、最初に当たった駒がこちら向きに利くか
  kingDirs.any (fun d =>
    match firstHit p s d 8 0 with
    | none => false
    | some (n, dist) =>
      match p.pieceAt n with
      | some pc =>
        pc.color == by_ &&
          (let v := orient by_ (-d.1, -d.2)
           (dist == 1 && (stepDirs pc.kind).contains v) || (slideDirs pc.kind).contains v)
      | none => false)

/-- `c` の玉が王手されているか(玉がなければ false)。 -/
def inCheck (p : Position) (c : Color) : Bool :=
  match p.kingSquare c with
  | some k => p.attacked k c.opp
  | none => false

end Position

/-! ## 指し手 -/

inductive Move
  /-- 盤上の駒を `src` から `dst` へ。`promote` は成り。 -/
  | normal (src dst : Nat) (promote : Bool)
  /-- 持駒 `k` を `dst` に打つ。 -/
  | drop (k : Kind) (dst : Nat)
deriving DecidableEq, Repr, Hashable, Inhabited

def Move.dst : Move → Nat
  | .normal _ d _ => d
  | .drop _ d => d

namespace Position

def setHand (p : Position) (c : Color) (k : Kind) (n : Nat) : Array Nat :=
  p.hands.set! (handIndex c k) n

/-- 指した後の局面。合法性は見ない(合法手に対してだけ意味がある)。 -/
def play (p : Position) : Move → Position
  | .drop k t =>
    { board := p.board.set! t (some ⟨p.side, k⟩)
      hands := p.setHand p.side k (p.hand p.side k - 1)
      side := p.side.opp }
  | .normal s t pr =>
    match p.pieceAt s with
    | none => { p with side := p.side.opp }
    | some pc =>
      let hands := match p.pieceAt t with
        | some cap =>
          if cap.kind == .king then p.hands
          else p.setHand p.side cap.kind.unpromote (p.hand p.side cap.kind.unpromote + 1)
        | none => p.hands
      let kind := if pr then pc.kind.promote?.getD pc.kind else pc.kind
      { board := (p.board.set! s none).set! t (some ⟨p.side, kind⟩)
        hands := hands
        side := p.side.opp }

/-- 方向 `d` に走って行けるマス(最初に駒がある所まで、その駒のマスを含む)。 -/
def slideTargets (p : Position) (s : Nat) (d : Int × Int) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    match offset s d with
    | none => []
    | some n => if (p.pieceAt n).isSome then [n] else n :: slideTargets p n d fuel

/-- 駒 `pc` が `s` から動けるマス(自分の駒のあるマスは除く)。 -/
def targets (p : Position) (pc : Piece) (s : Nat) : List Nat :=
  let jumps := if pc.kind == .knight then knightDirs else []
  let one := (jumps ++ stepDirs pc.kind).filterMap fun d => offset s (orient pc.color d)
  let far := (slideDirs pc.kind).flatMap fun d => p.slideTargets s (orient pc.color d) 8
  (one ++ far).filter fun t =>
    match p.pieceAt t with
    | some q => q.color != pc.color
    | none => true

/-- `s` の駒を `t` へ動かす手(成り・不成)。 -/
def movesTo (pc : Piece) (s t : Nat) : List Move :=
  let promo := pc.kind.promote?.isSome && (inZone pc.color s || inZone pc.color t)
  (if promo then [Move.normal s t true] else []) ++
    (if canStay pc.color pc.kind t then [Move.normal s t false] else [])

def boardMoves (p : Position) : List Move :=
  (List.range 81).flatMap fun s =>
    match p.pieceAt s with
    | some pc => if pc.color == p.side then (p.targets pc s).flatMap (movesTo pc s) else []
    | none => []

/-- 手番側の歩がある筋か(二歩の判定)。 -/
def pawnOnFile (p : Position) (f : Int) : Bool :=
  (List.range 81).any fun s => fileOf s == f && p.pieceAt s == some ⟨p.side, .pawn⟩

def dropMoves (p : Position) : List Move :=
  Kind.handKinds.flatMap fun k =>
    if p.hand p.side k == 0 then []
    else (List.range 81).filterMap fun t =>
      if (p.pieceAt t).isNone && canStay p.side k t && !(k == .pawn && p.pawnOnFile (fileOf t))
      then some (Move.drop k t) else none

/-- 擬似合法手: 駒の動き・成り・二歩・行き所のない駒は守るが、自玉の安全と打ち歩詰めは見ない。 -/
def pseudoMoves (p : Position) : List Move := p.boardMoves ++ p.dropMoves

/-- 自玉を王手にさらさない手(打ち歩詰めは見ない)。 -/
def safeMoves (p : Position) : List Move :=
  p.pseudoMoves.filter fun m => !(p.play m).inCheck p.side

/-- 打ち歩詰め: 歩を打って王手し、相手に逃れる手がない。 -/
def isPawnDropMate (p : Position) (m : Move) : Bool :=
  match m with
  | .drop .pawn _ =>
    let q := p.play m
    q.inCheck q.side && q.safeMoves.isEmpty
  | _ => false

/-- 合法手。 -/
def legalMoves (p : Position) : List Move :=
  p.safeMoves.filter fun m => !p.isPawnDropMate m

/-- 王手になる合法手。 -/
def checks (p : Position) : List Move :=
  p.legalMoves.filter fun m => (p.play m).inCheck p.side.opp

def perft (p : Position) : Nat → Nat
  | 0 => 1
  | d + 1 => (p.legalMoves.map fun m => (p.play m).perft d).sum

end Position

end Shogi
