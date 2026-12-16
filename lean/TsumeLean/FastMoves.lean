import TsumeLean.Shogi

/-!
# 速い合法手生成(仕様と等しいことを証明済み)

`Shogi.lean` の合法手生成は読みやすさを優先した仕様で、そのまま実行すると遅い
(指し手ごとに局面を作り直し、81 マスをなめて玉を探す)。このファイルでは
同じ結果を返す速い版を書き、仕様と**関数として等しい**ことを証明して
`@[csimp]` を付けます。`@[csimp]` は、このファイルを読み込んだ後にコンパイルされる
コード(チェッカー `Tsume.checkCert` など)の中の仕様の関数を、速い版に置き換えます。

- 定理の主張や証明は仕様の関数のままなので、健全性定理 `Tsume.checkCert_sound` も
  その公理も変わりません。
- 置き換えは等式の証明に基づくので、信頼するものは増えません(コンパイラを信頼する
  範囲は `native_decide` と同じ)。

速くする工夫:
- 指した後の局面を作らずに、盤面の参照だけを差し替えて利きを調べる(`lookAfter`)。
- 玉の位置は指す前に1回だけ求める。指し手が玉を動かす・取るときは仕様どおりに計算する。
- 方向ごとの利きの道筋(マスの列)を表にしておく。
-/

namespace Shogi

theorem Color.opp_opp (c : Color) : c.opp.opp = c := by cases c <;> rfl

namespace Position

/-! ## 盤面の参照を関数にした `attacked` -/

/-- `firstHit` の、盤面の参照 `look` を引数にした版。 -/
def firstHitL (look : Nat → Option Piece) (s : Nat) (d : Int × Int) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, dist =>
    match offset s d with
    | none => none
    | some n => if (look n).isSome then some (n, dist + 1) else firstHitL look n d fuel (dist + 1)

/-- 最初に当たった駒 `look n`(距離 `dist`、方向 `d` の先)が `by_` の駒で、こちら向きに利くか。 -/
def hitAttacks (look : Nat → Option Piece) (by_ : Color) (d : Int × Int) : Option (Nat × Nat) → Bool
  | none => false
  | some (n, dist) =>
    match look n with
    | some pc =>
      pc.color == by_ &&
        (let v := orient by_ (-d.1, -d.2)
         (dist == 1 && (stepDirs pc.kind).contains v) || (slideDirs pc.kind).contains v)
    | none => false

/-- `attacked` の、盤面の参照 `look` を引数にした版(仕様と同じ書き方)。 -/
def attackedL (look : Nat → Option Piece) (s : Nat) (by_ : Color) : Bool :=
  knightDirs.any (fun d =>
    let (df, dr) := orient by_ d
    match offset s (-df, -dr) with
    | some f => look f == some ⟨by_, .knight⟩
    | none => false) ||
  kingDirs.any (fun d => hitAttacks look by_ d (firstHitL look s d 8 0))

theorem firstHit_eq (p : Position) (s : Nat) (d : Int × Int) (fuel dist : Nat) :
    p.firstHit s d fuel dist = firstHitL p.pieceAt s d fuel dist := by
  induction fuel generalizing s dist with
  | zero => rfl
  | succ n ih =>
    simp only [firstHit, firstHitL]
    cases offset s d with
    | none => rfl
    | some x => simp only [ih]

theorem attacked_eq (p : Position) (s : Nat) (by_ : Color) :
    p.attacked s by_ = attackedL p.pieceAt s by_ := by
  simp only [attacked, attackedL, firstHit_eq]
  congr 1


/-! ## 利きの道筋の表 -/

/-- `s` から方向 `d` へたどるマスの列(盤外に出るまで、最大 `fuel` マス)。 -/
def rayList (s : Nat) (d : Int × Int) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    match offset s d with
    | none => []
    | some n => n :: rayList n d fuel

/-- マスの列のうち、最初に駒があるマスとその距離。 -/
def firstHitList (look : Nat → Option Piece) : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | n :: rest, dist => if (look n).isSome then some (n, dist + 1) else firstHitList look rest (dist + 1)

theorem firstHitL_eq_list (look : Nat → Option Piece) (s : Nat) (d : Int × Int) (fuel dist : Nat) :
    firstHitL look s d fuel dist = firstHitList look (rayList s d fuel) dist := by
  induction fuel generalizing s dist with
  | zero => rfl
  | succ n ih =>
    simp only [firstHitL, rayList]
    cases offset s d with
    | none => rfl
    | some x => simp only [firstHitList, ih]

/-- マスごとの、8 方向それぞれの (方向, 道筋)。起動時に1回だけ作る。 -/
def kingRays : Array (List ((Int × Int) × List Nat)) :=
  Array.ofFn (n := 81) fun s => kingDirs.map fun d => (d, rayList s.val d 8)

/-- `by_` の桂が `s` に利く位置(盤外は `none`)。 -/
def knightFrom (by_ : Color) (s : Nat) : List (Option Nat) :=
  knightDirs.map fun d =>
    let (df, dr) := orient by_ d
    offset s (-df, -dr)

def knightTableB : Array (List (Option Nat)) := Array.ofFn (n := 81) fun s => knightFrom .black s.val
def knightTableW : Array (List (Option Nat)) := Array.ofFn (n := 81) fun s => knightFrom .white s.val

def knightTable : Color → Array (List (Option Nat))
  | .black => knightTableB
  | .white => knightTableW

theorem knightTable_get (c : Color) (s : Nat) (h : s < 81) :
    (knightTable c)[s]? = some (knightFrom c s) := by
  cases c <;> simp [knightTable, knightTableB, knightTableW, h]

theorem kingRays_get (s : Nat) (h : s < 81) :
    kingRays[s]? = some (kingDirs.map fun d => (d, rayList s d 8)) := by
  simp [kingRays, h]

/-- `attackedL` を表引きで速くしたもの。 -/
def attackedT (look : Nat → Option Piece) (s : Nat) (by_ : Color) : Bool :=
  match (knightTable by_)[s]?, kingRays[s]? with
  | some kn, some rays =>
    kn.any (fun o => match o with
      | some f => look f == some ⟨by_, .knight⟩
      | none => false) ||
    rays.any fun (d, ray) => hitAttacks look by_ d (firstHitList look ray 0)
  | _, _ => attackedL look s by_

theorem attackedT_eq (look : Nat → Option Piece) (s : Nat) (by_ : Color) :
    attackedT look s by_ = attackedL look s by_ := by
  unfold attackedT
  by_cases h : s < 81
  · rw [knightTable_get by_ s h, kingRays_get s h]
    simp only [attackedL, knightFrom, List.any_map, firstHitL_eq_list]
    congr 1
  · have h1 : (knightTable by_)[s]? = none := by
      cases by_ <;> simp [knightTable, knightTableB, knightTableW] <;> omega
    rw [h1]

/-! ## 玉の位置を速く探す -/

def isKingOf (c : Color) : Option Piece → Bool
  | some ⟨c', .king⟩ => c' == c
  | _ => false

theorem isKingOf_eq (c : Color) (o : Option Piece) : isKingOf c o = (o == some ⟨c, .king⟩) := by
  rcases o with _ | ⟨c', k⟩
  · rfl
  · cases k <;> cases c' <;> cases c <;> rfl

def kingSqLoop (b : Array (Option Piece)) (c : Color) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i => if isKingOf c (b.getD i none) then some i else kingSqLoop b c n (i + 1)

theorem kingSqLoop_eq (p : Position) (c : Color) (n i : Nat) :
    kingSqLoop p.board c n i = (List.range' i n).find? fun s => p.pieceAt s == some ⟨c, .king⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [kingSqLoop, List.range'_succ, List.find?_cons, ih, isKingOf_eq]
    change (if (p.pieceAt i == some ⟨c, .king⟩) = true then _ else _) = _
    cases p.pieceAt i == some ⟨c, .king⟩ <;> rfl

def kingSquareF (p : Position) (c : Color) : Option Nat := kingSqLoop p.board c 81 0

@[csimp] theorem kingSquare_eq_F : @kingSquare = @kingSquareF := by
  funext p c
  simp only [kingSquareF, kingSqLoop_eq, kingSquare, List.range_eq_range']

/-! ## 指した後の盤面 -/

/-- 指した後の局面の `pieceAt`。局面を作らずに引く。 -/
def lookAfter (p : Position) (m : Move) (x : Nat) : Option Piece :=
  match m with
  | .drop k t => if x == t && t < p.board.size then some ⟨p.side, k⟩ else p.pieceAt x
  | .normal s t pr =>
    match p.pieceAt s with
    | none => p.pieceAt x
    | some pc =>
      if x == t && t < p.board.size then
        some ⟨p.side, if pr then pc.kind.promote?.getD pc.kind else pc.kind⟩
      else if x == s then none
      else p.pieceAt x

theorem pieceAt_set (b : Array (Option Piece)) (i x : Nat) (v : Option Piece) :
    (b.set! i v).getD x none = if x = i ∧ i < b.size then v else b.getD x none := by
  simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = x <;> by_cases h2 : i < b.size
  · subst h1; simp [h2]
  · subst h1; simp [h2]
  · simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

theorem size_set! (b : Array (Option Piece)) (i : Nat) (v : Option Piece) :
    (b.set! i v).size = b.size := by simp [Array.set!]

theorem pieceAt_lt {p : Position} {s : Nat} {pc : Piece} (h : p.pieceAt s = some pc) :
    s < p.board.size := by
  simp only [pieceAt, Array.getD_eq_getD_getElem?] at h
  apply Classical.byContradiction
  intro hc
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hc)] at h
  simp at h

theorem pieceAt_play (p : Position) (m : Move) (x : Nat) :
    (p.play m).pieceAt x = p.lookAfter m x := by
  cases m with
  | drop k t =>
    simp only [play, pieceAt, lookAfter, pieceAt_set]
    by_cases h1 : x = t <;> by_cases h2 : t < p.board.size <;> simp_all
  | normal s t pr =>
    simp only [lookAfter]
    cases hpc : p.pieceAt s with
    | none => simp only [play, hpc]; rfl
    | some pc =>
      have hs := pieceAt_lt hpc
      simp only [play]
      rw [hpc]
      simp only [pieceAt] at hpc hs ⊢
      rw [pieceAt_set, pieceAt_set, size_set!]
      by_cases h1 : x = t <;> by_cases h2 : t < p.board.size <;> by_cases h3 : x = s <;>
        simp_all

/-! ## 玉の位置 -/

/-- 指し手が `c` の玉の位置を変えない(玉を動かさず、玉を取らず、玉を置かない)ことの簡単な十分条件。 -/
def keepsKing (p : Position) (m : Move) (c : Color) : Bool :=
  match m with
  | .drop k t => p.pieceAt t != some ⟨c, .king⟩ && (p.side != c || k != .king)
  | .normal s t pr =>
    match p.pieceAt s with
    | none => true
    | some pc =>
      pc != ⟨c, .king⟩ && p.pieceAt t != some ⟨c, .king⟩ &&
        (p.side != c || (if pr then pc.kind.promote?.getD pc.kind else pc.kind) != .king)

theorem kingSquare_congr {p q : Position} {c : Color}
    (h : ∀ x, q.pieceAt x = some ⟨c, .king⟩ ↔ p.pieceAt x = some ⟨c, .king⟩) :
    q.kingSquare c = p.kingSquare c := by
  simp only [kingSquare]
  congr 1
  funext x
  exact Bool.eq_iff_iff.mpr (by simpa using h x)

theorem kingSquare_play (p : Position) (m : Move) (c : Color) (h : p.keepsKing m c = true) :
    (p.play m).kingSquare c = p.kingSquare c := by
  apply kingSquare_congr
  intro x
  rw [pieceAt_play]
  cases m with
  | drop k t =>
    simp only [keepsKing, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
    simp only [lookAfter]
    by_cases h1 : x = t <;> by_cases h2 : t < p.board.size <;> simp_all
    all_goals rcases h.2 with h | h <;> (try simp only [show ¬ t < p.board.size by omega]) <;> simp_all
  | normal s t pr =>
    simp only [lookAfter]
    simp only [keepsKing] at h
    split
    · rfl
    · rename_i pc hpc
      rw [hpc] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
      by_cases h1 : x = t <;> by_cases h2 : t < p.board.size <;> by_cases h3 : x = s <;>
        (try have h2' : ¬ t < p.board.size := by omega) <;> simp_all
      all_goals first
        | (rcases h.2 with h | h <;> simp_all <;> done)
        | (rcases h.2 with h | h <;> simp only [show ¬ t < p.board.size by omega] <;> simp_all <;> done)
        | (cases pc; simp_all)

theorem inCheck_eq (q : Position) (c : Color) :
    q.inCheck c = match q.kingSquare c with
      | some k => attackedL q.pieceAt k c.opp
      | none => false := by
  unfold inCheck
  cases q.kingSquare c <;> simp [attacked_eq]

/-! ## 玉の利き筋に触れない手 -/

/-- `attackedT _ k _` が見るかもしれないマス(桂の位置と 8 方向の道筋)。 -/
def relSq (k x : Nat) : Bool :=
  (knightFrom .black k).contains (some x) || (knightFrom .white k).contains (some x) ||
    kingDirs.any fun d => (rayList k d 8).contains x

/-- `relSq` の表。起動時に1回だけ作る。 -/
def relTable : Array (Array Bool) :=
  Array.ofFn (n := 81) fun k => Array.ofFn (n := 81) fun x => relSq k.val x.val

theorem firstHitList_congr (look look' : Nat → Option Piece) (ray : List Nat) (dist : Nat)
    (h : ∀ n ∈ ray, look n = look' n) :
    firstHitList look ray dist = firstHitList look' ray dist := by
  induction ray generalizing dist with
  | nil => rfl
  | cons n rest ih =>
    simp only [firstHitList, h n (List.mem_cons_self ..)]
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem firstHitList_mem (look : Nat → Option Piece) (ray : List Nat) (dist n d' : Nat)
    (h : firstHitList look ray dist = some (n, d')) : n ∈ ray := by
  induction ray generalizing dist with
  | nil => simp [firstHitList] at h
  | cons x rest ih =>
    simp only [firstHitList] at h
    split at h
    · simp at h; simp [h.1]
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem any_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all

theorem attackedT_congr (look look' : Nat → Option Piece) (k : Nat) (by_ : Color)
    (hk : k < 81) (h : ∀ x, relSq k x = true → look x = look' x) :
    attackedT look k by_ = attackedT look' k by_ := by
  unfold attackedT
  rw [knightTable_get by_ k hk, kingRays_get k hk]
  simp only
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    have hkn : ∀ f, some f ∈ knightFrom by_ k → look f = look' f := by
      intro f hf
      apply h
      cases by_ <;> simp [relSq, hf]
    constructor
    · rintro ⟨o, ho, h1⟩
      refine ⟨o, ho, ?_⟩
      cases o with
      | none => exact h1
      | some f => simp only at h1 ⊢; rw [← hkn f ho]; exact h1
    · rintro ⟨o, ho, h1⟩
      refine ⟨o, ho, ?_⟩
      cases o with
      | none => exact h1
      | some f => simp only at h1 ⊢; rw [hkn f ho]; exact h1
  · simp only [List.any_map]
    apply any_congr_mem
    intro d hd
    simp only [Function.comp]
    have hr : ∀ n ∈ rayList k d 8, look n = look' n := by
      intro n hn
      apply h
      simp only [relSq, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
      exact Or.inr ⟨d, hd, hn⟩
    rw [firstHitList_congr look look' _ 0 hr]
    cases e : firstHitList look' (rayList k d 8) 0 with
    | none => rfl
    | some r =>
      obtain ⟨n, dist⟩ := r
      have hn := firstHitList_mem _ _ _ _ _ e
      simp only [hitAttacks, hr n hn]

theorem lookAfter_of_ne (p : Position) (m : Move) (x : Nat)
    (h : match m with
      | .drop _ t => x ≠ t
      | .normal s t _ => x ≠ s ∧ x ≠ t) :
    p.lookAfter m x = p.pieceAt x := by
  cases m with
  | drop k t => simp [lookAfter, h]
  | normal s t pr =>
    simp only [lookAfter]
    split
    · rfl
    · simp [h.1, h.2]

/-- 指し手が `rel` の印のついたマス(または盤外)に触れるか。 -/
def touches (rel : Array Bool) : Move → Bool
  | .drop _ t => rel.getD t true
  | .normal s t _ => rel.getD s true || rel.getD t true

/-- 玉の位置、その利き筋の表、指す前に玉に利きがあるか。 -/
def kingInfo (p : Position) (c : Color) : Option (Nat × Array Bool × Bool) :=
  (p.kingSquare c).map fun k => (k, relTable.getD k #[], attackedT p.pieceAt k c.opp)

/-- 指した後に `c` の玉に利きがあるか。`ki` は指す前の `kingInfo p c`。 -/
def checkedAfter (p : Position) (ki : Option (Nat × Array Bool × Bool)) (m : Move) (c : Color) : Bool :=
  if p.keepsKing m c then
    match ki with
    | some (k, rel, base) => if touches rel m then attackedT (p.lookAfter m) k c.opp else base
    | none => false
  else (p.play m).inCheck c

theorem relTable_getD (k x : Nat) (h : (relTable.getD k #[]).getD x true = false) :
    k < 81 ∧ relSq k x = false := by
  by_cases hk : k < 81
  · by_cases hx : x < 81
    · simp_all [relTable, Array.getD_eq_getD_getElem?]
    · simp_all [relTable, Array.getD_eq_getD_getElem?]
  · simp_all [relTable, Array.getD_eq_getD_getElem?]

theorem checkedAfter_eq (p : Position) (m : Move) (c : Color) :
    p.checkedAfter (p.kingInfo c) m c = (p.play m).inCheck c := by
  simp only [checkedAfter, kingInfo]
  split
  · rename_i h
    rw [inCheck_eq, kingSquare_play p m c h]
    have : (p.play m).pieceAt = p.lookAfter m := funext (pieceAt_play p m)
    rw [this]
    cases p.kingSquare c with
    | none => rfl
    | some k =>
      simp only [Option.map, attackedT_eq]
      split
      · rfl
      · rename_i ht
        rw [← attackedT_eq, ← attackedT_eq]
        cases m with
        | drop k' t =>
          have := relTable_getD k t (by simpa [touches] using ht)
          symm
          apply attackedT_congr _ _ _ _ this.1
          intro x hx
          apply lookAfter_of_ne
          intro hxt; subst hxt; simp_all
        | normal s t pr =>
          simp only [touches, Bool.or_eq_true, not_or, Bool.not_eq_true] at ht
          have h1 := relTable_getD k s ht.1
          have h2 := relTable_getD k t ht.2
          symm
          apply attackedT_congr _ _ _ _ h1.1
          intro x hx
          apply lookAfter_of_ne
          constructor
          · intro hxs; subst hxs; simp_all
          · intro hxt; subst hxt; simp_all
  · rfl

/-! ## 二歩の判定と打つ手 -/

/-- `pawnOnFile` の、その筋の 9 マスだけを見る版。 -/
def pawnOnFileF (p : Position) (f : Int) : Bool :=
  if 1 ≤ f ∧ f ≤ 9 then
    (List.range 9).any fun r => p.pieceAt ((f - 1).toNat * 9 + r) == some ⟨p.side, .pawn⟩
  else false

theorem pawnOnFile_eq (p : Position) (f : Int) : p.pawnOnFile f = p.pawnOnFileF f := by
  unfold pawnOnFile pawnOnFileF
  split
  · rename_i hf
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, fileOf]
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      refine ⟨s % 9, by omega, ?_⟩
      have : (f - 1).toNat * 9 + s % 9 = s := by omega
      rw [this]; exact h2
    · rintro ⟨r, hr, h⟩
      exact ⟨(f - 1).toNat * 9 + r, by omega, by omega, h⟩
  · rename_i hf
    simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, beq_iff_eq, fileOf]
    intro s _ h
    exact hf (by omega)

/-- 筋ごとに手番側の歩があるか(添字 0 が 1 筋)。 -/
def pawnFiles (p : Position) : Array Bool :=
  Array.ofFn (n := 9) fun i => p.pawnOnFileF ((i.val : Nat) + 1 : Int)

def pawnOnFileAt (p : Position) (pf : Array Bool) (t : Nat) : Bool :=
  if t / 9 < 9 then pf.getD (t / 9) false else p.pawnOnFile (fileOf t)

theorem pawnOnFileAt_eq (p : Position) (t : Nat) :
    p.pawnOnFileAt p.pawnFiles t = p.pawnOnFile (fileOf t) := by
  unfold pawnOnFileAt
  split
  · rename_i h
    simp [pawnFiles, Array.getD_eq_getD_getElem?, h, pawnOnFile_eq, fileOf]
  · rfl

def dropMovesF (p : Position) : List Move :=
  let pf := p.pawnFiles
  Kind.handKinds.flatMap fun k =>
    if p.hand p.side k == 0 then []
    else (List.range 81).filterMap fun t =>
      if (p.pieceAt t).isNone && canStay p.side k t && !(k == .pawn && p.pawnOnFileAt pf t)
      then some (Move.drop k t) else none

theorem dropMoves_eq_F' (p : Position) : p.dropMoves = p.dropMovesF := by
  simp only [dropMoves, dropMovesF, pawnOnFileAt_eq]

def pseudoMovesF (p : Position) : List Move := p.boardMoves ++ p.dropMovesF

@[csimp] theorem pseudoMoves_eq_F : @pseudoMoves = @pseudoMovesF := by
  funext p
  simp only [pseudoMoves, pseudoMovesF, dropMoves_eq_F']

def inCheckF (q : Position) (c : Color) : Bool :=
  match q.kingSquare c with
  | some k => attackedT q.pieceAt k c.opp
  | none => false

@[csimp] theorem inCheck_eq_F : @inCheck = @inCheckF := by
  funext q c
  rw [inCheck_eq]
  simp only [inCheckF, attackedT_eq]

/-! ## 速い合法手生成 -/

def safeMovesF (p : Position) : List Move :=
  let kc := p.kingInfo p.side
  p.pseudoMoves.filter fun m => !p.checkedAfter kc m p.side

@[csimp] theorem safeMoves_eq_F : @safeMoves = @safeMovesF := by
  funext p
  simp only [safeMoves, safeMovesF, checkedAfter_eq]

theorem play_side (p : Position) (m : Move) : (p.play m).side = p.side.opp := by
  cases m with
  | drop k t => rfl
  | normal s t pr =>
    simp only [play]
    split <;> rfl

/-- 打ち歩詰め。`ko` は相手玉の位置。王手かどうかを先に局面を作らずに調べる。 -/
def isPawnDropMateF (p : Position) (ko : Option (Nat × Array Bool × Bool)) (m : Move) : Bool :=
  match m with
  | .drop .pawn _ => p.checkedAfter ko m p.side.opp && (p.play m).safeMovesF.isEmpty
  | _ => false

def legalMovesF (p : Position) : List Move :=
  let kc := p.kingInfo p.side
  let ko := p.kingInfo p.side.opp
  p.pseudoMoves.filter fun m => !p.checkedAfter kc m p.side && !p.isPawnDropMateF ko m

theorem isPawnDropMate_eq (p : Position) (m : Move) :
    p.isPawnDropMate m = p.isPawnDropMateF (p.kingInfo p.side.opp) m := by
  cases m with
  | normal => rfl
  | drop k t =>
    cases k <;> simp [isPawnDropMate, isPawnDropMateF, safeMoves_eq_F, checkedAfter_eq, play_side]

@[csimp] theorem legalMoves_eq_F : @legalMoves = @legalMovesF := by
  funext p
  simp only [legalMoves, legalMovesF, safeMoves, List.filter_filter, checkedAfter_eq,
    isPawnDropMate_eq]
  congr 1
  funext m
  exact Bool.and_comm _ _

def checksF (p : Position) : List Move :=
  let ko := p.kingInfo p.side.opp
  p.legalMovesF.filter fun m => p.checkedAfter ko m p.side.opp

theorem checks_eq_F : @checks = @checksF := by
  funext p
  simp only [checks, checksF, checkedAfter_eq, legalMoves_eq_F]

/-! ## 王手だけを作る

相手玉の利き筋(`relTable`)に触れず、相手玉の位置も変えない手は、指す前に王手でなければ
指した後も王手にならない(`checkedAfter` の定義から)。そこで、打つ手は利き筋のマスにだけ
作り、盤上の手もその条件で先に絞ってから、合法かどうかと王手かどうかを調べる。 -/

/-- 王手になり得る手か(`false` なら、指す前に王手でない限り王手にならない)。 -/
def mayCheck (p : Position) (rel : Array Bool) (m : Move) : Bool :=
  touches rel m || !p.keepsKing m p.side.opp

/-- 打つ手のうち `mayCheck` を満たすもの。 -/
def dropChecks (p : Position) (rel : Array Bool) : List Move :=
  let pf := p.pawnFiles
  Kind.handKinds.flatMap fun k =>
    if p.hand p.side k == 0 then []
    else (List.range 81).filterMap fun t =>
      if (p.pieceAt t).isNone && canStay p.side k t && !(k == .pawn && p.pawnOnFileAt pf t) &&
          p.mayCheck rel (Move.drop k t)
      then some (Move.drop k t) else none

theorem dropChecks_eq (p : Position) (rel : Array Bool) :
    p.dropChecks rel = p.dropMovesF.filter (p.mayCheck rel) := by
  simp only [dropChecks, dropMovesF, List.filter_flatMap]
  congr 1
  funext k
  split
  · rfl
  · rw [List.filter_filterMap]
    congr 1
    funext t
    generalize ((p.pieceAt t).isNone && canStay p.side k t &&
      !(k == .pawn && p.pawnOnFileAt p.pawnFiles t)) = c
    cases c <;> cases hm : p.mayCheck rel (Move.drop k t) <;> simp [Option.filter, hm]

theorem checkedAfter_of_not_mayCheck (p : Position) (k : Nat) (rel : Array Bool) (m : Move)
    (h : p.mayCheck rel m = false) :
    p.checkedAfter (some (k, rel, false)) m p.side.opp = false := by
  simp only [mayCheck, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  simp [checkedAfter, h.1, h.2]

def checksG (p : Position) : List Move :=
  match p.kingInfo p.side.opp with
  | some (k, rel, false) =>
    let ko := some (k, rel, false)
    let kc := p.kingInfo p.side
    (p.boardMoves.filter (p.mayCheck rel) ++ p.dropChecks rel).filter fun m =>
      p.checkedAfter ko m p.side.opp && (!p.checkedAfter kc m p.side && !p.isPawnDropMateF ko m)
  | _ => p.checksF

theorem checksF_eq_G (p : Position) : p.checksF = p.checksG := by
  unfold checksG
  split
  · rename_i k rel hki
    simp only [checksF, legalMovesF, hki, List.filter_filter, dropChecks_eq]
    rw [pseudoMoves_eq_F]
    simp only [pseudoMovesF]
    rw [← List.filter_append, List.filter_filter]
    apply List.filter_congr
    intro m _
    cases hm : p.mayCheck rel m
    · simp [checkedAfter_of_not_mayCheck p k rel m hm]
    · simp
  · rfl

@[csimp] theorem checks_eq_G : @checks = @checksG := by
  funext p
  rw [checks_eq_F, checksF_eq_G]

/-- `perft` を、このファイルの後でコンパイルし直したもの(速い合法手生成を使う)。 -/
def perftF (p : Position) : Nat → Nat
  | 0 => 1
  | d + 1 => (p.legalMoves.map fun m => (p.play m).perftF d).sum

@[csimp] theorem perft_eq_F : @perft = @perftF := by
  funext p d
  induction d generalizing p with
  | zero => rfl
  | succ d ih => simp only [perft, perftF, ih]

end Position
end Shogi

namespace Shogi.Position

/-! ## 1手が合法か(全合法手を作らずに調べる) -/

/-- `m` が合法手か(チェッカーが使う。定義は仕様の `legalMoves` そのもの)。 -/
def isLegal (p : Position) (m : Move) : Bool := p.legalMoves.contains m

/-- `m` が王手になる合法手か(チェッカーが使う。定義は仕様の `checks` そのもの)。 -/
def isCheck (p : Position) (m : Move) : Bool := p.checks.contains m

/-- 盤上の `s` の駒の擬似合法手(`boardMoves` の `s` の分)。 -/
def movesFromSq (p : Position) (s : Nat) : List Move :=
  match p.pieceAt s with
  | some pc => if pc.color == p.side then (p.targets pc s).flatMap (movesTo pc s) else []
  | none => []

theorem boardMoves_eq (p : Position) : p.boardMoves = (List.range 81).flatMap p.movesFromSq := rfl

theorem movesFromSq_src {p : Position} {s : Nat} {m : Move} (h : m ∈ p.movesFromSq s) :
    ∃ t pr, m = .normal s t pr := by
  unfold movesFromSq at h
  split at h
  · split at h
    · simp only [List.mem_flatMap, movesTo, List.mem_append] at h
      obtain ⟨t, _, h⟩ := h
      rcases h with h | h <;> (split at h <;> simp_all)
    · simp at h
  · simp at h

theorem mem_dropMoves {p : Position} {m : Move} (h : m ∈ p.dropMoves) : ∃ k t, m = .drop k t := by
  simp only [dropMoves, List.mem_flatMap] at h
  obtain ⟨k, _, h⟩ := h
  split at h
  · simp at h
  · simp only [List.mem_filterMap] at h
    obtain ⟨t, _, h⟩ := h
    split at h
    · simp only [Option.some.injEq] at h; exact ⟨_, _, h.symm⟩
    · simp at h

/-- 擬似合法手か。 -/
def isPseudo (p : Position) : Move → Bool
  | .normal s t pr => decide (s < 81) && (p.movesFromSq s).contains (.normal s t pr)
  | .drop k t =>
    Kind.handKinds.contains k && !(p.hand p.side k == 0) && decide (t < 81) &&
      ((p.pieceAt t).isNone && canStay p.side k t && !(k == .pawn && p.pawnOnFileF (fileOf t)))

theorem isPseudo_iff (p : Position) (m : Move) : p.isPseudo m = true ↔ m ∈ p.pseudoMoves := by
  simp only [pseudoMoves, List.mem_append, boardMoves_eq, List.mem_flatMap, List.mem_range]
  cases m with
  | normal s t pr =>
    have hd : Move.normal s t pr ∉ p.dropMoves := fun h => by
      obtain ⟨_, _, h⟩ := mem_dropMoves h; cases h
    simp only [isPseudo, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, hd, or_false]
    constructor
    · rintro ⟨hs, h⟩; exact ⟨s, hs, h⟩
    · rintro ⟨s', hs', h⟩
      obtain ⟨_, _, e⟩ := movesFromSq_src h
      cases e
      exact ⟨hs', h⟩
  | drop k t =>
    have hb : ¬ ∃ s, s < 81 ∧ Move.drop k t ∈ p.movesFromSq s := fun ⟨_, _, h⟩ => by
      obtain ⟨_, _, e⟩ := movesFromSq_src h; cases e
    simp only [hb, false_or, isPseudo, dropMoves, List.mem_flatMap, ← pawnOnFile_eq]
    constructor
    · intro h
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
      refine ⟨k, h.1.1.1, ?_⟩
      have hh : (p.hand p.side k == 0) = false := by simpa using h.1.1.2
      simp only [hh, Bool.false_eq_true, ↓reduceIte]
      simp only [List.mem_filterMap, List.mem_range]
      exact ⟨t, h.1.2, by simp [h.2]⟩
    · rintro ⟨k', hk', h⟩
      split at h
      · simp at h
      · rename_i hh
        simp only [List.mem_filterMap, List.mem_range] at h
        obtain ⟨t', ht', h⟩ := h
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Move.drop.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp_all
        · simp at h

def isLegalF (p : Position) (m : Move) : Bool :=
  p.isPseudo m && !p.checkedAfter (p.kingInfo p.side) m p.side &&
    !p.isPawnDropMateF (p.kingInfo p.side.opp) m

theorem mem_legalMovesF (p : Position) (m : Move) : m ∈ p.legalMovesF ↔ p.isLegalF m = true := by
  simp only [isLegalF, legalMovesF, List.mem_filter, Bool.and_eq_true, ← isPseudo_iff, and_assoc]

@[csimp] theorem isLegal_eq_F : @isLegal = @isLegalF := by
  funext p m
  apply Bool.eq_iff_iff.mpr
  simp only [isLegal, legalMoves_eq_F, List.contains_iff_mem, mem_legalMovesF]

def isCheckF (p : Position) (m : Move) : Bool :=
  p.isLegalF m && p.checkedAfter (p.kingInfo p.side.opp) m p.side.opp

@[csimp] theorem isCheck_eq_F : @isCheck = @isCheckF := by
  funext p m
  apply Bool.eq_iff_iff.mpr
  simp only [isCheck, isCheckF, checks_eq_F, checksF, List.contains_iff_mem, List.mem_filter,
    Bool.and_eq_true, mem_legalMovesF]

end Shogi.Position
