import Std.Data.HashSet
import Std.Data.HashMap
import Lean.Data.Json
import TsumeLean.Sfen
import TsumeLean.Spec
import TsumeLean.FastMoves

/-!
# 証拠(certificate)とチェッカー

Rust の検証器が出す `tsume-cert/1`(`docs/cert-format.md`、規約 `poc-1`)と、
その前の `tsume-cert/0`(規約 `poc-0`)を読みます。

チェッカーは探索をしません。各項目の局所条件を `Shogi.lean` の合法手で確かめる
だけです。正しさ(健全性)は `Soundness.lean` で証明します。証拠の読み込み、
手数の計算(`computeLens`)、局面の索引(ハッシュ表)、手順前後の合流のたどり方は、
どれも信頼しなくてよい部分です(結果をチェッカーが確かめ直すため)。
-/

namespace Tsume
open Shogi

/-- 詰みの証明 DAG のノード。 -/
inductive Node
  /-- 攻方手番の局面 `pos` で王手 `mv` を指し、その後の局面がノード `child`。 -/
  | or (pos : Position) (mv : Move) (child : Nat)
  /-- 玉方手番の局面 `pos`。`replies` は応手とその後のノード。空なら詰み。 -/
  | and (pos : Position) (replies : Array (Move × Nat))
  /-- 本手順の `ply` 手目の局面(`tsume-cert/1`)。手順前後の合流先としてだけ使う。 -/
  | ref (pos : Position) (ply : Nat)
deriving Inhabited

def Node.pos : Node → Position
  | .or p _ _ => p
  | .and p _ => p
  | .ref p _ => p

/-- 不詰の証拠: 玉方手番の局面の集合と、各局面で選ぶ応手。 -/
structure NoMate where
  entries : Array (Position × Move)
deriving Inhabited

/-- 「手数によらず詰まない」を表す深さ(Rust の `u32::MAX`)。 -/
def unbounded : Nat := 4294967295

/-- 手数つき不詰の証拠: (玉方手番の局面, 深さ d, 応手)。その局面から d 手以内に詰まない。 -/
structure NoMateWithin where
  entries : Array (Position × Nat × Move)
  /-- 局面 → 項目の番号(読み込み時に作る。信頼不要)。 -/
  index : Std.HashMap Position Nat
deriving Inhabited

/-- 本手順以外の王手の証拠。 -/
inductive AltCheck
  | noMate (nm : NoMate)
  /-- 攻方最短: 本手順の残り以内では詰まない。 -/
  | longer (w : NoMateWithin)
  /-- 手順前後: 本手順より短くは詰まず(`within`)、`node` の証明をたどると本手順に合流する。 -/
  | transposition (node : Nat) (within : NoMateWithin)
  /-- 最終手余詰(規約 `lean-2` だけ): 最後の攻方の手の代わりに指して、すぐ詰む。 -/
  | lastMoveMate
deriving Inhabited

/-- 本手順以外の応手の証拠。 -/
inductive AltReply
  | mate (node : Nat)
  | futile (capture : Move) (node : Nat)
deriving Inhabited

structure Cert where
  /-- 証拠が使う規約(`rules` が `poc-2` で始まれば最終手余詰を許す)。 -/
  rules : Rules
  start : Position
  mainLine : List Move
  nodes : Array Node
  /-- (手目(0 始まり), 別の王手) → 証拠 -/
  attacker : Std.HashMap (Nat × Move) AltCheck
  /-- (手目, 別の応手) → 証拠 -/
  defender : Std.HashMap (Nat × Move) AltReply

/-- 詰みの証明の手数として「使えない」ことを表す大きな値(`ref` ノードと、それを含むノード)。 -/
def bigLen : Nat := 1000000000

/-- 検査の文脈。 -/
structure Ctx where
  /-- 規約。 -/
  R : Rules
  /-- 攻方。 -/
  a : Color
  /-- 本手順の局面 `P_0 … P_n`。 -/
  main : Array Position
  /-- 本手順の手数。 -/
  n : Nat
  /-- 局面 → 本手順の何手目か(信頼不要。引いた結果を `main` で確かめる)。 -/
  mainIdx : Std.HashMap Position Nat
  nodes : Array Node
  /-- 各ノードの「何手以内に詰むか」の主張(信頼不要)。 -/
  lens : Array Nat
  /-- 本手順の局面(`ref`)を本手順の残り手数で数えたときの主張(信頼不要。手順前後の検査用)。 -/
  lensM : Array Nat

/-! ## チェッカー本体(健全性を証明する部分) -/

section Checker
variable (cx : Ctx)

/-- ノード `c` の局面が `q` で、その手数 + 1 が `n` 以下。 -/
def childOK (c : Nat) (q : Position) (n : Nat) : Bool :=
  (match cx.nodes[c]? with
   | some nd => nd.pos == q
   | none => false) && cx.lens.getD c 0 + 1 ≤ n

/-- `lensM` での子の条件(局面は `childOK` で確かめる)。 -/
def childOKM (c : Nat) (n : Nat) : Bool := cx.lensM.getD c 0 + 1 ≤ n

/-- ノード `i` の局所条件。`lens[i]` が「`i` の局面から何手以内に詰むか」の主張。 -/
def nodeOK (i : Nat) : Bool :=
  match cx.nodes[i]? with
  | none => false
  | some (.or p m c) =>
    (p.side == cx.a && p.isCheck m && childOK cx c (p.play m) (cx.lens.getD i 0)) &&
      childOKM cx c (cx.lensM.getD i 0)
  | some (.and p rs) =>
    (p.side != cx.a && p.inCheck p.side &&
      p.legalMoves.all fun r =>
        rs.any fun (r', c) => r' == r && childOK cx c (p.play r) (cx.lens.getD i 0)) &&
      rs.all fun (_, c) => childOKM cx c (cx.lensM.getD i 0)
  | some (.ref p j) =>
    bigLen ≤ cx.lens.getD i 0 && (cx.main[j]? == some p && cx.n - j ≤ cx.lensM.getD i 0)

def allNodesOK : Bool := (List.range cx.nodes.size).all (nodeOK cx)

/-- ノード `i` の局面が `q` で、`k` 手以内に詰むという主張。 -/
def nodeIs (i : Nat) (q : Position) (k : Nat) : Bool :=
  (match cx.nodes[i]? with
   | some nd => nd.pos == q
   | none => false) && cx.lens.getD i 0 ≤ k && cx.lens.getD i 0 < bigLen

/-- ノード `i` の局面が `q` で、本手順の局面を本手順の手数で数えて `k` 手以内に詰む。 -/
def nodeIsM (i : Nat) (q : Position) (k : Nat) : Bool :=
  (match cx.nodes[i]? with
   | some nd => nd.pos == q
   | none => false) && cx.lensM.getD i 0 ≤ k

/-- 不詰の証拠を `root`(玉方手番)について検査する。 -/
def noMateOK (root : Position) (nm : NoMate) : Bool :=
  let keys : Std.HashSet Position := Std.HashSet.ofList (nm.entries.toList.map Prod.fst)
  keys.contains root &&
    nm.entries.toList.all fun (p, r) =>
      p.side != cx.a && p.isLegal r &&
        (let q := p.play r
         q.side == cx.a && q.checks.all fun c => keys.contains (q.play c))

/-- `t` が本手順の `P_j` で、`x < n - j`。 -/
def mainRef (t : Position) (x : Nat) : Bool :=
  x < unbounded &&
  match cx.mainIdx[t]? with
  | some j => cx.main[j]? == some t && x < cx.n - j
  | none => false

/-- 手数つき不詰の証拠で、玉方手番の `t` から `need` 手以内に詰まないと言えるか。 -/
def covers (w : NoMateWithin) (t : Position) (need : Nat) : Bool :=
  t.side != cx.a &&
    ((need < 2 && !(t.inCheck t.side && t.legalMoves.isEmpty)) ||
     mainRef cx t need ||
     match w.index[t]? with
     | some e =>
       match w.entries[e]? with
       | some (s, d, _) => s == t && need ≤ d
       | none => false
     | none => false)

/-- 手数つき不詰の証拠の1項目。 -/
def withinEntryOK (w : NoMateWithin) (e : Position × Nat × Move) : Bool :=
  let (s, d, r) := e
  s.side != cx.a && s.isLegal r &&
    (let q := s.play r
     q.side == cx.a &&
       (d < 2 || (d < unbounded && mainRef cx q (d - 1)) ||
        q.checks.all fun c => covers cx w (q.play c) (if unbounded ≤ d then unbounded else d - 2)))

def withinOK (w : NoMateWithin) (root : Position) (depth : Nat) : Bool :=
  covers cx w root depth && w.entries.toList.all (withinEntryOK cx w)

def isInterpositionB (p : Position) (r : Move) : Bool :=
  (p.pieceAt r.dst).isNone &&
  match r with
  | .drop _ _ => true
  | .normal s _ _ => (p.pieceAt s).map Piece.kind != some .king

/-- 玉方の局面 `q`(ノード `nd`)で、応手 `m` 以外のどの応手も `x` 手以内に詰む。 -/
def longestOK (nd : Node) (q : Position) (m : Move) (x : Nat) : Bool :=
  match nd with
  | .and _ rs =>
    q.legalMoves.all fun r => r == m ||
      rs.any fun (r', c') => r' == r && nodeIsM cx c' (q.play r) x
  | _ => false

/-- 手順前後の合流をたどる。ノード `i`(局面は `q`)から、合法な手で `ref` に着き、
着くまでの手数 `steps` と `ref` からの残りの和が `k` になるか。玉方の手は最長の応手
(ほかの応手はどれも残り `k - steps - 1` 手以内に詰む)。`fuel` はたどる上限。 -/
def mergeOK (choose : Nat → Option (Move × Nat)) (k : Nat) : Nat → Nat → Position → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, i, q, steps =>
    match cx.nodes[i]? with
    | some (.ref p j) =>
      p == q && cx.main[j]? == some q && j ≤ cx.n && steps + (cx.n - j) == k
    | some nd =>
      nd.pos == q &&
      match choose i with
      | some (m, c) =>
        (if q.side == cx.a then q.isCheck m
         else q.isLegal m && longestOK cx nd q m (k - steps - 1)) &&
          mergeOK choose k fuel c (q.play m) (steps + 1)
      | none => false
    | none => false

variable (choose : Nat → Option (Move × Nat))

/-- `P_ply` での別の王手 `c`。`k = n - ply - 1` は本手順で王手の後に残る手数。 -/
def altCheckOK (alt : Option AltCheck) (p : Position) (c : Move) (k : Nat) : Bool :=
  match alt with
  | some (.noMate nm) => noMateOK cx (p.play c) nm
  | some (.longer w) => withinOK cx w (p.play c) k
  | some (.transposition i w) =>
    withinOK cx w (p.play c) (k - 1) && mergeOK cx choose k (cx.n + 1) i (p.play c) 0
  | some .lastMoveMate =>
    cx.R.lastMoveMate && k == 0 && (p.play c).inCheck (p.play c).side && (p.play c).legalMoves.isEmpty
  | none => false

def altReplyOK (alt : Option AltReply) (p : Position) (r : Move) (k : Nat) : Bool :=
  match alt with
  | some (.mate i) => nodeIs cx i (p.play r) k
  | some (.futile cap i) =>
    isInterpositionB p r && (p.play r).isCheck cap && cap.dst == r.dst &&
      nodeIs cx i ((p.play r).play cap) (k + 1)
  | none => false

variable (attacker : Nat → Move → Option AltCheck) (defender : Nat → Move → Option AltReply)

/-- 本手順の検査。`ply` は手目(0 始まり)。 -/
def lineOK : Position → List Move → Nat → Bool
  | p, [], _ => p.side != cx.a && p.inCheck p.side && p.legalMoves.isEmpty && p.handCount cx.a == 0
  | p, m :: rest, ply =>
    (if p.side == cx.a then
      p.isCheck m &&
        p.checks.all fun c => c == m || altCheckOK cx choose (attacker ply c) p c rest.length
    else
      p.isLegal m &&
        p.legalMoves.all fun r => r == m || altReplyOK cx (defender ply r) p r rest.length)
    && lineOK (p.play m) rest (ply + 1)

end Checker

/-! ## 信頼不要の下ごしらえ -/

/-- 各ノードの詰み手数。Rust は子を親より先に出すので、前から1回なめれば足りる。
`ref` と、子が後ろにあるノードは `bigLen` 以上にして、詰みの証明としては使えなくする。 -/
def computeLens (nodes : Array Node) : Array Nat := Id.run do
  let mut lens : Array Nat := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    let l := match nodes[i]! with
      | .or _ _ c => if c < i then lens[c]! + 1 else bigLen
      | .and _ rs => rs.foldl (fun acc (_, c) => if c < i then max acc (lens[c]! + 1) else bigLen) 0
      | .ref _ _ => bigLen
    lens := lens.push l
  return lens

/-- `computeLens` と同じだが、`ref` は本手順の残り手数(`n - j`)。 -/
def computeLensM (nodes : Array Node) (n : Nat) : Array Nat := Id.run do
  let mut lens : Array Nat := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    let l := match nodes[i]! with
      | .or _ _ c => if c < i then lens[c]! + 1 else bigLen
      | .and _ rs => rs.foldl (fun acc (_, c) => if c < i then max acc (lens[c]! + 1) else bigLen) 0
      | .ref _ j => n - j
    lens := lens.push l
  return lens

/-- 手順前後の合流をたどるときの選び方: 各ノードから `ref` までの手数(`ref` は本手順の残り)
を前から計算し、玉方は手数が最大の応手のうち `ref` に着くものを選ぶ(Rust の
`dag_len_merge` と同じ考え方)。 -/
def computeChoice (nodes : Array Node) (n : Nat) : Array (Option (Move × Nat)) := Id.run do
  -- (手数, 合流するか)
  let mut info : Array (Nat × Bool) := Array.mkEmpty nodes.size
  let mut choice : Array (Option (Move × Nat)) := Array.mkEmpty nodes.size
  for i in [0:nodes.size] do
    match nodes[i]! with
    | .ref _ j =>
      info := info.push (n - j, true)
      choice := choice.push none
    | .or _ m c =>
      let (l, mg) := if c < i then info[c]! else (0, false)
      info := info.push (l + 1, mg)
      choice := choice.push (some (m, c))
    | .and _ rs =>
      let mut best : Nat := 0
      let mut mg := false
      let mut ch : Option (Move × Nat) := none
      for (r, c) in rs do
        let (l, m) := if c < i then info[c]! else (0, false)
        if l + 1 > best then
          best := l + 1; mg := m; ch := if m then some (r, c) else none
        else if l + 1 == best && m && !mg then
          mg := true; ch := some (r, c)
      info := info.push (best, mg)
      choice := choice.push ch
  return choice

/-- 証拠全体を検査する。`start` と `line` は主張したい初期局面と本手順。 -/
def checkCert (start : Position) (line : List Move) (c : Cert) (R : Rules := Rules.lean1) : Bool :=
  let main := (mainPositions start line).toArray
  let mainIdx : Std.HashMap Position Nat :=
    (List.range main.size).foldl (fun m j => m.insert main[j]! j) {}
  let cx : Ctx := { R, a := start.side, main, n := line.length, mainIdx, nodes := c.nodes,
                    lens := computeLens c.nodes, lensM := computeLensM c.nodes line.length }
  let choice := computeChoice c.nodes line.length
  allNodesOK cx &&
    lineOK cx (fun i => choice[i]?.join) (fun i m => c.attacker[(i, m)]?)
      (fun i m => c.defender[(i, m)]?) start line 0

/-! ## JSON の読み込み(信頼不要) -/

section Json
open Lean (Json)

/-- 読み込み中の局面の共有表(同じ SFEN は同じ `Position` を指す。メモリ節約、信頼不要)。 -/
abbrev ParseM := StateT (Std.HashMap Position Position) (Except String)

private def intern (p : Position) : ParseM Position := do
  match (← get)[p]? with
  | some q => return q
  | none => modify (·.insert p p); return p

private def pos (j : Json) : ParseM Position := do intern (← parseSfen (← j.getStr?))
private def mv (j : Json) : ParseM Move := do parseUsi (← j.getStr?)
private def pair (j : Json) : Except String (Json × Json) := do
  let a ← j.getArr?
  if h : a.size = 2 then return (a[0], a[1]) else throw "2要素の配列でない"

def parseNode (j : Json) : ParseM Node := do
  match ← (← j.getObjVal? "t").getStr? with
  | "Or" =>
    let p ← pos (← j.getObjVal? "sfen")
    let m ← mv (← j.getObjVal? "mv")
    let c ← (← j.getObjVal? "child").getNat?
    return .or p m c
  | "And" =>
    let rs ← (← (← j.getObjVal? "replies").getArr?).mapM fun x => do
      let (m, c) ← pair x
      return (← mv m, ← c.getNat?)
    return .and (← pos (← j.getObjVal? "sfen")) rs
  | "Ref" =>
    let p ← pos (← j.getObjVal? "sfen")
    return .ref p (← (← j.getObjVal? "ply").getNat?)
  | t => throw s!"未知のノード: {t}"

/-- 項目の局面: `tsume-cert/2` では先頭が根、以降は `[親までの差分, 王手, …]` で親の項目から作る。
`tsume-cert/1` と同じ `[SFEN, …]` も読める。作った局面はチェッカーが検査するので、ここは信頼不要。 -/
private def entryPos (root : Position) (done : Array (Position × Move)) (a : Array Json) (k : Nat) :
    ParseM (Position × Nat) := do
  if k = 0 then return (root, 0)
  match a[0]! with
  | .str s => return (← intern (← parseSfen s), 1)
  | x =>
    let d ← x.getNat?
    if d = 0 ∨ d > k then throw "親の差分が範囲外"
    let (pp, pr) := done[k - d]!
    return (← intern ((pp.play pr).play (← mv a[1]!)), 2)

def parseNoMate (root : Position) (j : Json) : ParseM NoMate := do
  let es ← (← j.getObjVal? "entries").getArr?
  let mut out : Array (Position × Move) := #[]
  for x in es do
    let a ← x.getArr?
    let (p, o) ← if a.size == 2 && (a[0]!.getStr?).isOk then pure (← pos a[0]!, 1) else entryPos root out a out.size
    out := out.push (p, ← mv a[o]!)
  return ⟨out⟩

def parseNoMateWithin (root : Position) (j : Json) : ParseM NoMateWithin := do
  let es ← (← j.getObjVal? "entries").getArr?
  let mut entries : Array (Position × Nat × Move) := #[]
  let mut done : Array (Position × Move) := #[]
  for x in es do
    let a ← x.getArr?
    let (p, o) ← if a.size == 3 && (a[0]!.getStr?).isOk then pure (← pos a[0]!, 1)
      else entryPos root done a entries.size
    let r ← mv a[o+1]!
    entries := entries.push (p, ← a[o]!.getNat?, r)
    done := done.push (p, r)
  let index := (List.range entries.size).foldl (fun m i => m.insert entries[i]!.1 i) {}
  return { entries, index }

def parseAltCheck (root : Position) (j : Json) : ParseM AltCheck := do
  match ← (← j.getObjVal? "t").getStr? with
  | "NoMate" => return .noMate (← parseNoMate root j)
  | "Longer" => return .longer (← parseNoMateWithin root j)
  | "Transposition" =>
    return .transposition (← (← j.getObjVal? "node").getNat?)
      (← parseNoMateWithin root (← j.getObjVal? "within"))
  | "LastMoveMate" => return .lastMoveMate
  | t => throw s!"未知の王手の証拠: {t}"

def parseAltReply (j : Json) : ParseM AltReply := do
  match ← (← j.getObjVal? "t").getStr? with
  | "Mate" => return .mate (← (← j.getObjVal? "node").getNat?)
  | "Futile" => return .futile (← mv (← j.getObjVal? "capture")) (← (← j.getObjVal? "node").getNat?)
  | t => throw s!"未知の応手の証拠: {t}"

def supportedFormats : List String := ["tsume-cert/0", "tsume-cert/1", "tsume-cert/2"]

def parseCert (j : Json) : ParseM Cert := do
  let fmt ← (← j.getObjVal? "format").getStr?
  if !supportedFormats.contains fmt then throw s!"未知の形式: {fmt}"
  let rulesS ← (← j.getObjVal? "rules").getStr?
  let rules := if rulesS.startsWith "poc-2" then Rules.lean2 else Rules.lean1
  let start ← pos (← j.getObjVal? "start_sfen")
  let line ← (← (← j.getObjVal? "main_line").getArr?).toList.mapM mv
  let nodes ← (← (← j.getObjVal? "nodes").getArr?).mapM parseNode
  let linePos := line.foldl (fun (acc : Array Position) m => acc.push (acc.back!.play m)) #[start]
  let mut attacker : Std.HashMap (Nat × Move) AltCheck := {}
  for ap in ← (← j.getObjVal? "attacker_plies").getArr? do
    let ply ← (← ap.getObjVal? "ply").getNat?
    for alt in ← (← ap.getObjVal? "alternatives").getArr? do
      let (m, c) ← pair alt
      let m ← mv m
      let root := (linePos.getD ply start).play m
      attacker := attacker.insert (ply, m) (← parseAltCheck root c)
  let mut defender : Std.HashMap (Nat × Move) AltReply := {}
  for dp in ← (← j.getObjVal? "defender_plies").getArr? do
    let ply ← (← dp.getObjVal? "ply").getNat?
    for alt in ← (← dp.getObjVal? "alternatives").getArr? do
      let (m, c) ← pair alt
      defender := defender.insert (ply, ← mv m) (← parseAltReply c)
  return { rules, start, mainLine := line, nodes, attacker, defender }

def parseCertString (s : String) : Except String Cert := do
  (parseCert (← Json.parse s)).run' {}

end Json

end Tsume
