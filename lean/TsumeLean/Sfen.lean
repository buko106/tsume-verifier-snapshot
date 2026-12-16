import TsumeLean.Shogi

/-!
# SFEN と USI の読み書き

定理の主張に出てくる初期局面と本手順は、ここで SFEN / USI 文字列から作ります。
読み込みが正しいかは、書き出し(`toSfen`)との往復と Rust 側との比較で確かめます。
-/

namespace Shogi

def Kind.ofChar? (c : Char) : Option Kind :=
  match c.toUpper with
  | 'P' => some .pawn | 'L' => some .lance | 'N' => some .knight | 'S' => some .silver
  | 'G' => some .gold | 'B' => some .bishop | 'R' => some .rook | 'K' => some .king
  | _ => none

def Kind.sfen : Kind → String
  | .pawn => "P" | .lance => "L" | .knight => "N" | .silver => "S" | .gold => "G"
  | .bishop => "B" | .rook => "R" | .king => "K"
  | .proPawn => "+P" | .proLance => "+L" | .proKnight => "+N" | .proSilver => "+S"
  | .horse => "+B" | .dragon => "+R"

def emptyPosition : Position :=
  { board := Array.replicate 81 none, hands := Array.replicate 14 0, side := .black }

def squareName (s : Nat) : String :=
  toString (fileOf s) ++ (Char.ofNat ('a'.toNat + s % 9)).toString

def parseSquare? (f r : Char) : Option Nat :=
  if '1' ≤ f ∧ f ≤ '9' ∧ 'a' ≤ r ∧ r ≤ 'i' then
    sqOf (f.toNat - '0'.toNat : Nat) (r.toNat - 'a'.toNat + 1 : Nat)
  else none

/-- 駒 28 種の `some` を1つずつ作っておき、読み込んだ局面どうしで共有する(メモリ節約)。 -/
private def kindsAll : List Kind :=
  [.pawn, .lance, .knight, .silver, .gold, .bishop, .rook, .king,
   .proPawn, .proLance, .proKnight, .proSilver, .horse, .dragon]

private def pieceTable : List (Piece × Option Piece) :=
  ([Color.black, Color.white].flatMap fun c => kindsAll.map fun k => (⟨c, k⟩, some ⟨c, k⟩))

@[noinline] private def sharedPiece (p : Piece) : Option Piece :=
  match pieceTable.find? (·.1 == p) with
  | some (_, o) => o
  | none => some p

private def parseRow (rank : Nat) (row : List Char) (board : Array (Option Piece)) :
    Except String (Array (Option Piece)) := do
  let mut file : Int := 9
  let mut promoted := false
  let mut b := board
  for c in row do
    if c == '+' then
      promoted := true
    else if c.isDigit then
      file := file - (c.toNat - '0'.toNat : Nat)
    else
      let some k0 := Kind.ofChar? c | throw s!"不明な駒文字: {c}"
      let k ← if promoted then
          match k0.promote? with
          | some k => pure k
          | none => throw s!"成れない駒に +: {c}"
        else pure k0
      promoted := false
      let some s := sqOf file rank | throw "段の筋数が多すぎる"
      b := b.set! s (sharedPiece ⟨if c.isUpper then .black else .white, k⟩)
      file := file - 1
  if file != 0 then throw "段の筋数が 9 でない"
  return b

/-- SFEN を読む(手数フィールドは省略可)。 -/
def parseSfen (s : String) : Except String Position := do
  let ws := (s.splitOn " ").filter (· ≠ "")
  let boardS :: sideS :: rest := ws | throw s!"SFEN が短い: {s}"
  let handS := rest.headD "-"
  let rows := boardS.splitOn "/"
  if rows.length != 9 then throw s!"盤面の段数が 9 でない: {s}"
  let mut board := emptyPosition.board
  let mut rank := 1
  for row in rows do
    board ← parseRow rank row.toList board
    rank := rank + 1
  let side ← match sideS with
    | "b" => pure Color.black
    | "w" => pure Color.white
    | _ => throw s!"手番は b か w: {s}"
  let mut hands := emptyPosition.hands
  if handS != "-" then
    let mut n := 0
    for c in handS.toList do
      if c.isDigit then
        n := n * 10 + (c.toNat - '0'.toNat)
      else
        let some k := Kind.ofChar? c | throw s!"持駒の駒文字: {c}"
        if k.handIdx ≥ 7 then throw s!"持駒にできない駒: {c}"
        let i := handIndex (if c.isUpper then .black else .white) k
        hands := hands.set! i (hands[i]! + (if n == 0 then 1 else n))
        n := 0
  return { board, hands, side }

/-- 手数フィールドなしの SFEN(Rust の `Position::sfen` と同じ書式)。 -/
def Position.toSfen (p : Position) : String := Id.run do
  let mut out := ""
  for rank in [1:10] do
    let mut empty := 0
    for i in [0:9] do
      let file : Int := 9 - i
      match (sqOf file rank).bind p.pieceAt with
      | none => empty := empty + 1
      | some pc =>
        if empty > 0 then
          out := out ++ toString empty
          empty := 0
        let s := pc.kind.sfen
        out := out ++ (if pc.color == .black then s else s.toLower)
    if empty > 0 then out := out ++ toString empty
    if rank < 9 then out := out.push '/'
  out := out ++ (if p.side == .black then " b " else " w ")
  let mut h := ""
  for c in [Color.black, Color.white] do
    for k in [Kind.rook, .bishop, .gold, .silver, .knight, .lance, .pawn] do
      let n := p.hand c k
      if n == 0 then continue
      if n > 1 then h := h ++ toString n
      h := h ++ (if c == .black then k.sfen else k.sfen.toLower)
  return out ++ (if h.isEmpty then "-" else h)

def Move.usi : Move → String
  | .drop k t => k.sfen ++ "*" ++ squareName t
  | .normal s t pr => squareName s ++ squareName t ++ (if pr then "+" else "")

def parseUsi (s : String) : Except String Move :=
  match s.toList with
  | [k, '*', f, r] =>
    match Kind.ofChar? k, parseSquare? f r with
    | some kind, some t => if kind.handIdx < 7 then .ok (.drop kind t) else .error s!"打てない駒: {s}"
    | _, _ => .error s!"指し手が読めない: {s}"
  | [f1, r1, f2, r2] =>
    match parseSquare? f1 r1, parseSquare? f2 r2 with
    | some a, some b => .ok (.normal a b false)
    | _, _ => .error s!"指し手が読めない: {s}"
  | [f1, r1, f2, r2, '+'] =>
    match parseSquare? f1 r1, parseSquare? f2 r2 with
    | some a, some b => .ok (.normal a b true)
    | _, _ => .error s!"指し手が読めない: {s}"
  | _ => .error s!"指し手が読めない: {s}"

def parseUsiLine (s : String) : Except String (List Move) :=
  ((s.splitOn " ").filter (· ≠ "")).mapM parseUsi

/-- 定理の主張に書くための、失敗したら空の局面になる版。 -/
def sfen! (s : String) : Position := (parseSfen s).toOption.getD emptyPosition

def usi! (s : String) : List Move := (parseUsiLine s).toOption.getD []

end Shogi
