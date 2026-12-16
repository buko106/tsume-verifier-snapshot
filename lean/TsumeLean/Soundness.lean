import TsumeLean.Spec
import TsumeLean.Cert

/-!
# チェッカーの健全性

`checkCert start line c = true` ならば `IsCompleteTsume start line`。

証明は「各項目の局所条件が通れば大域的な性質が成り立つ」型の帰納法だけです。
将棋のルール(`legalMoves` など)の中身には、「指すと手番が替わる」以外は立ち入りません。

手数つき不詰の証拠は本手順の局面を「残り手数より短くは詰まない」として参照するので、
その主張(下の `MainLB`)と証拠の各項目の主張を、深さについての1本の帰納法で同時に示します
(`docs/cert-format.md` の「本手順の局面を参照してよい理由」を形式化したもの)。
-/

namespace Tsume
open Shogi

/-! ## 基本の補題 -/

theorem mw_zero {a : Color} {p : Position} :
    MateWithin a 0 p ↔ p.side ≠ a ∧ Mated p := by rw [MateWithin]

theorem mw_succ {a : Color} {n : Nat} {p : Position} :
    MateWithin a (n + 1) p ↔
      MateWithin a 0 p ∨
      (p.side = a ∧ ∃ m ∈ p.checks, MateWithin a n (p.play m)) ∨
      (p.side ≠ a ∧ p.inCheck p.side = true ∧ ∀ r ∈ p.legalMoves, MateWithin a n (p.play r)) :=
  by rw [MateWithin.eq_2]

theorem MateWithin.succ {a : Color} {n : Nat} {p : Position}
    (h : MateWithin a n p) : MateWithin a (n + 1) p := by
  induction n generalizing p with
  | zero => exact mw_succ.mpr (Or.inl h)
  | succ n ih =>
    rw [mw_succ] at h
    rw [mw_succ]
    rcases h with h | ⟨hs, m, hm, h⟩ | ⟨hs, hc, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hs, m, hm, ih h⟩)
    · exact Or.inr (Or.inr ⟨hs, hc, fun r hr => ih (h r hr)⟩)

theorem MateWithin.mono {a : Color} {n m : Nat} {p : Position}
    (h : MateWithin a n p) (hle : n ≤ m) : MateWithin a m p := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem OnMain.mono {L : List Position} {n m : Nat} {p : Position}
    (h : OnMain L n p) (hle : n ≤ m) : OnMain L m p := by
  obtain ⟨j, hj, hp, hl⟩ := h; exact ⟨j, hj, hp, by omega⟩

theorem mwm_succ {a : Color} {L : List Position} {n : Nat} {p : Position} :
    MateWithinM a L (n + 1) p ↔
      OnMain L (n + 1) p ∨ MateWithinM a L 0 p ∨
      (p.side = a ∧ ∃ m ∈ p.checks, MateWithinM a L n (p.play m)) ∨
      (p.side ≠ a ∧ p.inCheck p.side = true ∧ ∀ r ∈ p.legalMoves, MateWithinM a L n (p.play r)) :=
  by rw [MateWithinM.eq_2]

theorem MateWithinM.succ {a : Color} {L : List Position} {n : Nat} {p : Position}
    (h : MateWithinM a L n p) : MateWithinM a L (n + 1) p := by
  induction n generalizing p with
  | zero => exact mwm_succ.mpr (Or.inr (Or.inl h))
  | succ n ih =>
    rw [mwm_succ] at h
    rw [mwm_succ]
    rcases h with h | h | ⟨hs, m, hm, h⟩ | ⟨hs, hc, h⟩
    · exact Or.inl (h.mono (by omega))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hs, m, hm, ih h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hs, hc, fun r hr => ih (h r hr)⟩))

theorem MateWithinM.mono {a : Color} {L : List Position} {n m : Nat} {p : Position}
    (h : MateWithinM a L n p) (hle : n ≤ m) : MateWithinM a L m p := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem mwm_of_onMain {a : Color} {L : List Position} {n : Nat} {p : Position}
    (h : OnMain L n p) : MateWithinM a L n p := by
  cases n with
  | zero => rw [MateWithinM.eq_1]; exact Or.inl h
  | succ n => exact mwm_succ.mpr (Or.inl h)

theorem mated_of {a : Color} {p : Position} (hs : p.side ≠ a) (hc : p.inCheck p.side = true)
    (hl : p.legalMoves = []) : MateWithin a 0 p := mw_zero.mpr ⟨hs, hc, hl⟩

theorem play_side (p : Position) (m : Move) : (p.play m).side = p.side.opp := by
  cases m with
  | drop k t => rfl
  | normal s t pr =>
    simp only [Position.play]
    split <;> rfl

theorem opp_of_ne {c a : Color} (h : c ≠ a) : c.opp = a := by
  cases c <;> cases a <;> simp_all [Color.opp]

/-- 合法手のある局面は 0 手で詰んではいない。 -/
theorem not_mw0_of_legal {a : Color} {p : Position} {r : Move} (hr : r ∈ p.legalMoves) :
    ¬ MateWithin a 0 p := by
  intro h; obtain ⟨_, _, hl⟩ := mw_zero.mp h; rw [hl] at hr; simp at hr

/-- 攻方手番の局面は 0 手で詰んではいない。 -/
theorem not_mw0_of_side {a : Color} {p : Position} (h : p.side = a) : ¬ MateWithin a 0 p :=
  fun h0 => (mw_zero.mp h0).1 h

/-- 玉方手番で詰んでいない局面は 1 手以内にも詰まない。 -/
theorem not_mw1 {a : Color} {t : Position} (hs : t.side ≠ a)
    (hn : ¬ (t.inCheck t.side = true ∧ t.legalMoves = [])) : ¬ MateWithin a 1 t := by
  intro h
  rcases mw_succ.mp h with h0 | ⟨hsa, _⟩ | ⟨_, hc, hall⟩
  · exact hn (mw_zero.mp h0).2
  · exact hs hsa
  · cases hl : t.legalMoves with
    | nil => exact hn ⟨hc, hl⟩
    | cons r rs =>
      have := hall r (by simp [hl])
      exact not_mw0_of_side (by rw [play_side, opp_of_ne hs]) this

/-! ## 詰みの証明 DAG -/

section
variable {cx : Ctx}

theorem nodes_sound (hall : allNodesOK cx = true) :
    ∀ n i nd, cx.nodes[i]? = some nd → cx.lens.getD i 0 = n → n < bigLen →
      MateWithin cx.a n nd.pos := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i nd hi hlen hbig
  have hlt : i < cx.nodes.size := by
    rcases Array.getElem?_eq_some_iff.mp hi with ⟨h, _⟩; exact h
  have hok : nodeOK cx i = true := by
    simp only [allNodesOK, List.all_eq_true, List.mem_range] at hall
    exact hall i hlt
  have child : ∀ c q k, childOK cx c q (cx.lens.getD i 0) = true → cx.lens.getD i 0 = k + 1 →
      MateWithin cx.a k q := by
    intro c q k hc hk
    simp only [childOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hpos, hl⟩ := hc
    split at hpos
    · rename_i nd' hnd'
      have hq : nd'.pos = q := by simpa using hpos
      have := ih (cx.lens.getD c 0) (by omega) c nd' hnd' rfl (by omega)
      rw [hq] at this
      exact this.mono (by omega)
    · simp at hpos
  unfold nodeOK at hok
  rw [hi] at hok
  cases nd with
  | or p m c =>
    simp only [Bool.and_eq_true, beq_iff_eq, Position.isCheck, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨hs, hm⟩, hc⟩, _⟩ := hok
    have hpos : cx.lens.getD i 0 ≠ 0 := by
      simp only [childOK, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    subst hk
    exact mw_succ.mpr (Or.inr (Or.inl ⟨hs, m, hm, child c _ k hc hlen⟩))
  | and p rs =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Array.any_eq_true] at hok
    obtain ⟨⟨⟨hs, hc⟩, hrs⟩, _⟩ := hok
    cases n with
    | zero =>
      apply mated_of hs hc
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨j, hj, hjr⟩ := hrs r hr
      simp only [Bool.and_eq_true, childOK, decide_eq_true_eq] at hjr
      omega
    | succ k =>
      refine mw_succ.mpr (Or.inr (Or.inr ⟨hs, hc, fun r hr => ?_⟩))
      obtain ⟨j, hj, hjr⟩ := hrs r hr
      simp only [beq_iff_eq] at hjr
      obtain ⟨_, hcj⟩ := hjr
      exact child _ _ k hcj hlen
  | ref p j =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have := hok.1
    omega

/-- `lensM` の主張は、本手順の局面を本手順の手数で数えた詰み(`MateWithinM`)として正しい。 -/
theorem nodesM_sound (hall : allNodesOK cx = true) {L : List Position}
    (hL : cx.main = L.toArray) (hLn : L.length = cx.n + 1) :
    ∀ n i nd, cx.nodes[i]? = some nd → cx.lensM.getD i 0 = n →
      MateWithinM cx.a L n nd.pos := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i nd hi hlen
  have hlt : i < cx.nodes.size := by
    rcases Array.getElem?_eq_some_iff.mp hi with ⟨h, _⟩; exact h
  have hok : nodeOK cx i = true := by
    simp only [allNodesOK, List.all_eq_true, List.mem_range] at hall
    exact hall i hlt
  have child : ∀ c q k, childOK cx c q (cx.lens.getD i 0) = true → childOKM cx c (cx.lensM.getD i 0) = true →
      cx.lensM.getD i 0 = k + 1 → MateWithinM cx.a L k q := by
    intro c q k hc hcm hk
    simp only [childOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [childOKM, decide_eq_true_eq] at hcm
    obtain ⟨hpos, _⟩ := hc
    split at hpos
    · rename_i nd' hnd'
      have hq : nd'.pos = q := by simpa using hpos
      have := ih (cx.lensM.getD c 0) (by omega) c nd' hnd' rfl
      rw [hq] at this
      exact this.mono (by omega)
    · simp at hpos
  unfold nodeOK at hok
  rw [hi] at hok
  cases nd with
  | or p m c =>
    simp only [Bool.and_eq_true, beq_iff_eq, Position.isCheck, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨hs, hm⟩, hc⟩, hcm⟩ := hok
    have hpos : cx.lensM.getD i 0 ≠ 0 := by
      simp only [childOKM, decide_eq_true_eq] at hcm; omega
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    subst hk
    exact mwm_succ.mpr (Or.inr (Or.inr (Or.inl ⟨hs, m, hm, child c _ k hc hcm hlen⟩)))
  | and p rs =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Array.any_eq_true,
      Array.all_eq_true] at hok
    obtain ⟨⟨⟨hs, hc⟩, hrs⟩, hall'⟩ := hok
    cases n with
    | zero =>
      rw [MateWithinM.eq_1]
      refine Or.inr ⟨hs, hc, ?_⟩
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨j, hj, _⟩ := hrs r hr
      have := hall' j hj
      simp only [childOKM, decide_eq_true_eq] at this
      omega
    | succ k =>
      refine mwm_succ.mpr (Or.inr (Or.inr (Or.inr ⟨hs, hc, fun r hr => ?_⟩)))
      obtain ⟨j, hj, hjr⟩ := hrs r hr
      simp only [beq_iff_eq] at hjr
      obtain ⟨_, hcj⟩ := hjr
      exact child _ _ k hcj (hall' j hj) hlen
  | ref p j =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨_, hj, hle⟩ := hok
    apply mwm_of_onMain
    rw [hL] at hj
    have hjl : j < L.length := by
      rcases Array.getElem?_eq_some_iff.mp hj with ⟨h, _⟩; simpa using h
    refine ⟨j, hjl, ?_, by show L.length - 1 - j ≤ n; omega⟩
    rw [List.getD_eq_getElem?_getD]
    simp only [List.getElem?_toArray] at hj
    simp [hj, Node.pos]

theorem nodeIsM_sound (hall : allNodesOK cx = true) {L : List Position}
    (hL : cx.main = L.toArray) (hLn : L.length = cx.n + 1) {i : Nat} {q : Position} {k : Nat}
    (h : nodeIsM cx i q k = true) : MateWithinM cx.a L k q := by
  simp only [nodeIsM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hl⟩ := h
  split at hpos
  · rename_i nd hnd
    have hq : nd.pos = q := by simpa using hpos
    have := nodesM_sound hall hL hLn _ i nd hnd rfl
    rw [hq] at this
    exact this.mono hl
  · simp at hpos

theorem nodeIs_sound (hall : allNodesOK cx = true) {i : Nat} {q : Position} {k : Nat}
    (h : nodeIs cx i q k = true) : MateWithin cx.a k q := by
  simp only [nodeIs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpos, hl⟩, hbig⟩ := h
  split at hpos
  · rename_i nd hnd
    have hq : nd.pos = q := by simpa using hpos
    have := nodes_sound hall _ i nd hnd rfl hbig
    rw [hq] at this
    exact this.mono hl
  · simp at hpos

/-! ## 不詰の証拠 -/

theorem noMate_sound {root : Position} {nm : NoMate}
    (h : noMateOK cx root nm = true) : ∀ k, ¬ MateWithin cx.a k root := by
  simp only [noMateOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hroot, hall⟩ := h
  generalize hkeys : (Std.HashSet.ofList (nm.entries.toList.map Prod.fst) : Std.HashSet Position)
    = keys at hroot hall
  have entry : ∀ q, keys.contains q = true → ∃ r, q.side ≠ cx.a ∧ r ∈ q.legalMoves ∧
      (q.play r).side = cx.a ∧
      ∀ c ∈ (q.play r).checks, keys.contains ((q.play r).play c) = true := by
    intro q hq
    rw [← hkeys, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at hq
    obtain ⟨⟨q', r⟩, he, rfl⟩ := hq
    have := hall (q', r) he
    simp only [bne_iff_ne, ne_eq, beq_iff_eq, Position.isLegal, List.contains_iff_mem] at this
    obtain ⟨⟨hs, hr⟩, hs', hc⟩ := this
    exact ⟨r, hs, hr, hs', hc⟩
  suffices ∀ k q, keys.contains q = true → ¬ MateWithin cx.a k q from fun k => this k root hroot
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro q hq hm
  obtain ⟨r, hs, hr, hs', hc⟩ := entry q hq
  cases k with
  | zero => exact not_mw0_of_legal hr hm
  | succ j =>
    rcases mw_succ.mp hm with h0 | ⟨hsa, _⟩ | ⟨_, _, hall'⟩
    · exact not_mw0_of_legal hr h0
    · exact hs hsa
    · have hj := hall' r hr
      cases j with
      | zero => exact not_mw0_of_side hs' hj
      | succ i =>
        rcases mw_succ.mp hj with h0 | ⟨_, c, hcm, hi⟩ | ⟨hne, _⟩
        · exact not_mw0_of_side hs' h0
        · exact ih i (by omega) _ (hc c hcm) hi
        · exact hne hs'

/-! ## 手数つき不詰の証拠 -/

/-- 本手順の局面の下界: `P_j` から `d < n - j` 手以内には詰まない。 -/
def MainLB (cx : Ctx) (d : Nat) : Prop :=
  ∀ j t, cx.main[j]? = some t → d < cx.n - j → ¬ MateWithin cx.a d t

/-- 手数つき不詰の証拠 `w` の項目の主張(深さ `d` について)。 -/
def EntryLB (cx : Ctx) (w : NoMateWithin) (d : Nat) : Prop :=
  ∀ e ∈ w.entries.toList, d ≤ e.2.1 → ¬ MateWithin cx.a d e.1

def WOK (cx : Ctx) (w : NoMateWithin) : Prop :=
  w.entries.toList.all (withinEntryOK cx w) = true

theorem entry_facts {w : NoMateWithin} (hw : WOK cx w) {e : Position × Nat × Move}
    (he : e ∈ w.entries.toList) :
    e.1.side ≠ cx.a ∧ e.2.2 ∈ e.1.legalMoves ∧ (e.1.play e.2.2).side = cx.a ∧
      (e.2.1 < 2 ∨ (e.2.1 < unbounded ∧ mainRef cx (e.1.play e.2.2) (e.2.1 - 1) = true) ∨
       ∀ c ∈ (e.1.play e.2.2).checks,
         covers cx w ((e.1.play e.2.2).play c)
           (if unbounded ≤ e.2.1 then unbounded else e.2.1 - 2) = true) := by
  have := List.all_eq_true.mp hw e he
  obtain ⟨s, d, r⟩ := e
  simp only [withinEntryOK, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Position.isLegal, List.contains_iff_mem, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  obtain ⟨⟨hs, hr⟩, hq, hrest⟩ := this
  exact ⟨hs, hr, hq, or_assoc.mp hrest⟩

theorem mainRef_facts {t : Position} {x : Nat} (h : mainRef cx t x = true) :
    x < unbounded ∧ ∃ j, cx.main[j]? = some t ∧ x < cx.n - j := by
  simp only [mainRef, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hx, h⟩ := h
  refine ⟨hx, ?_⟩
  split at h
  · rename_i j _
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨j, h.1, h.2⟩
  · simp at h

/-- `covers` の3つの場合。 -/
theorem covers_cases {w : NoMateWithin} {t : Position} {need : Nat}
    (h : covers cx w t need = true) :
    t.side ≠ cx.a ∧
      ((need < 2 ∧ ¬ (t.inCheck t.side = true ∧ t.legalMoves = [])) ∨
       mainRef cx t need = true ∨
       ∃ e ∈ w.entries.toList, e.1 = t ∧ need ≤ e.2.1) := by
  simp only [covers, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, List.isEmpty_eq_false_iff] at h
  obtain ⟨hs, h⟩ := h
  refine ⟨hs, ?_⟩
  rcases h with (⟨hn, hc⟩ | hm) | he
  · left
    refine ⟨hn, fun ⟨h1, h2⟩ => ?_⟩
    rcases hc with hc | hc
    · simp [h1] at hc
    · exact hc h2
  · exact Or.inr (Or.inl hm)
  · right; right
    split at he
    · rename_i e _
      split at he
      · rename_i s d r hse
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
        exact ⟨(s, d, r), Array.mem_toList_iff.mpr (Array.mem_of_getElem? hse), he.1, he.2⟩
      · simp at he
    · simp at he

/-- 深さによらない項目(`unbounded`)は、手数によらず詰まない。 -/
theorem unbounded_sound {w : NoMateWithin} (hw : WOK cx w) :
    ∀ k, ∀ e ∈ w.entries.toList, unbounded ≤ e.2.1 → ¬ MateWithin cx.a k e.1 := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro e he hd hm
  obtain ⟨hs, hr, hq, hrest⟩ := entry_facts hw he
  have hnext : ∀ c ∈ (e.1.play e.2.2).checks, ∃ e' ∈ w.entries.toList,
      e'.1 = (e.1.play e.2.2).play c ∧ unbounded ≤ e'.2.1 := by
    intro c hc
    rcases hrest with h2 | ⟨hlt, _⟩ | hall
    · simp only [unbounded] at hd; omega
    · omega
    · have := hall c hc
      simp only [hd, ite_true] at this
      obtain ⟨_, h⟩ := covers_cases this
      rcases h with ⟨hn, _⟩ | hm | he'
      · simp [unbounded] at hn
      · have := (mainRef_facts hm).1; omega
      · exact he'
  cases k with
  | zero => exact not_mw0_of_legal hr hm
  | succ j =>
    rcases mw_succ.mp hm with h0 | ⟨hsa, _⟩ | ⟨_, _, hall'⟩
    · exact not_mw0_of_legal hr h0
    · exact hs hsa
    · have hj := hall' _ hr
      cases j with
      | zero => exact not_mw0_of_side hq hj
      | succ i =>
        rcases mw_succ.mp hj with h0 | ⟨_, c, hcm, hi⟩ | ⟨hne, _⟩
        · exact not_mw0_of_side hq h0
        · obtain ⟨e', he', heq, hd'⟩ := hnext c hcm
          rw [← heq] at hi
          exact ih i (by omega) e' he' hd' hi
        · exact hne hq

/-- `covers` から、深さ `d ≤ need` の不詰を引き出す(深さ `d` の主張を前提に)。 -/
theorem covers_sound {w : NoMateWithin} {t : Position} {need d : Nat}
    (h : covers cx w t need = true) (hA : MainLB cx d) (hE : EntryLB cx w d) (hd : d ≤ need) :
    ¬ MateWithin cx.a d t := by
  obtain ⟨hs, h⟩ := covers_cases h
  rcases h with ⟨hn, hnm⟩ | hm | ⟨e, he, rfl, hle⟩
  · intro hmw
    cases d with
    | zero => exact hnm (mw_zero.mp hmw).2
    | succ d =>
      cases d with
      | zero => exact not_mw1 hs hnm hmw
      | succ d => omega
  · obtain ⟨_, j, hj, hlt⟩ := mainRef_facts hm
    exact hA j t hj (by omega)
  · exact hE e he (by omega)

/-! ## 本手順の事実 -/

/-- 別の王手について、チェッカーから分かること。 -/
def AltFact (cx : Ctx) (q : Position) (k : Nat) : Prop :=
  (∀ k', ¬ MateWithin cx.a k' q) ∨
  (∃ w D, WOK cx w ∧ covers cx w q D = true ∧ k - 1 ≤ D) ∨
  k = 0

/-- 本手順の `j` 手目について、チェッカーから分かること。 -/
def PlyFact (cx : Ctx) (main : List Position) (line : List Move) (j : Nat) : Prop :=
  ∀ P m, main[j]? = some P → line[j]? = some m →
    main[j + 1]? = some (P.play m) ∧
    (P.side = cx.a → m ∈ P.checks ∧
      ∀ c ∈ P.checks, c ≠ m → AltFact cx (P.play c) (line.length - j - 1)) ∧
    (P.side ≠ cx.a → m ∈ P.legalMoves)

theorem mainPositions_length (p : Position) (line : List Move) :
    (mainPositions p line).length = line.length + 1 := by
  induction line generalizing p with
  | nil => rfl
  | cons m ms ih => simp [mainPositions, ih]

theorem altCheck_fact {choose} {alt : Option AltCheck} {p : Position} {c : Move} {k : Nat}
    (h : altCheckOK cx choose alt p c k = true) : AltFact cx (p.play c) k := by
  unfold altCheckOK at h
  split at h
  · exact Or.inl (noMate_sound h)
  · rename_i w
    simp only [withinOK, Bool.and_eq_true] at h
    exact Or.inr (Or.inl ⟨w, k, h.2, h.1, by omega⟩)
  · rename_i i w
    simp only [withinOK, Bool.and_eq_true] at h
    exact Or.inr (Or.inl ⟨w, k - 1, h.1.2, h.1.1, Nat.le_refl _⟩)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr (Or.inr h.1.1.2)
  · simp at h

theorem lineOK_facts {choose attacker defender} :
    ∀ line p ply, lineOK cx choose attacker defender p line ply = true →
      ∀ j, PlyFact cx (mainPositions p line) line j := by
  intro line
  induction line with
  | nil => intro p ply _ j P m _ hm; simp at hm
  | cons m rest ih =>
    intro p ply h j P m' hP hm'
    simp only [lineOK, Bool.and_eq_true] at h
    obtain ⟨hhere, hrest⟩ := h
    cases j with
    | succ j =>
      simp only [mainPositions, List.getElem?_cons_succ, List.length_cons] at hP hm' ⊢
      have := ih _ _ hrest j P m' hP hm'
      simpa [Nat.add_sub_add_right] using this
    | zero =>
      simp only [mainPositions, List.getElem?_cons_zero, Option.some.injEq,
        List.length_cons] at hP hm' ⊢
      subst hP; subst hm'
      refine ⟨?_, ?_, ?_⟩
      · cases rest <;> simp [mainPositions]
      · intro hs
        have hs' : (p.side == cx.a) = true := by simpa using hs
        simp only [hs', ↓reduceIte] at hhere
        simp only [Bool.and_eq_true, Position.isCheck, List.contains_iff_mem, List.all_eq_true,
          Bool.or_eq_true, beq_iff_eq] at hhere
        obtain ⟨hm, halt⟩ := hhere
        refine ⟨hm, fun c hc hne => ?_⟩
        rcases halt c hc with heq | hok
        · exact absurd heq hne
        · simpa using altCheck_fact hok
      · intro hs
        have hs' : ¬ (p.side == cx.a) = true := by simpa using hs
        simp only [hs', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Position.isLegal, List.contains_iff_mem] at hhere
        exact hhere.1

/-- 主補題: 本手順の下界と、手数つき不詰の証拠の項目の主張は、どの深さでも成り立つ。 -/
theorem within_main_sound (start : Position) (line : List Move)
    (hmain : cx.main = (mainPositions start line).toArray) (hn : cx.n = line.length)
    (hfacts : ∀ j, PlyFact cx (mainPositions start line) line j) :
    ∀ d, MainLB cx d ∧ ∀ w, WOK cx w → EntryLB cx w d := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  have hmainj : ∀ j : Nat, cx.main[j]? = (mainPositions start line)[j]? := by
    intro j; rw [hmain]; simp
  constructor
  · -- 本手順の局面
    intro j t ht hlt hmw
    rw [hmainj] at ht
    have hjlt : j < line.length := by omega
    obtain ⟨m, hm⟩ : ∃ m, line[j]? = some m := ⟨line[j], List.getElem?_eq_getElem hjlt⟩
    obtain ⟨hnext, hatt, hdef⟩ := hfacts j t m ht hm
    have hnext' : cx.main[j + 1]? = some (t.play m) := by rw [hmainj]; exact hnext
    by_cases hs : t.side = cx.a
    · obtain ⟨_, halt⟩ := hatt hs
      cases d with
      | zero => exact not_mw0_of_side hs hmw
      | succ d =>
        rcases mw_succ.mp hmw with h0 | ⟨_, c, hc, hcm⟩ | ⟨hne, _⟩
        · exact not_mw0_of_side hs h0
        · by_cases hcm' : c = m
          · subst hcm'
            exact (ih d (by omega)).1 (j + 1) _ hnext' (by omega) hcm
          · rcases halt c hc hcm' with hnm | ⟨w, D, hw, hcov, hD⟩ | hk0
            · exact hnm d hcm
            · have ⟨hA, hE⟩ := ih d (by omega)
              exact covers_sound hcov hA (hE w hw) (by omega) hcm
            · omega
        · exact hne hs
    · have hml := hdef hs
      cases d with
      | zero => exact not_mw0_of_legal hml hmw
      | succ d =>
        rcases mw_succ.mp hmw with h0 | ⟨hsa, _⟩ | ⟨_, _, hall⟩
        · exact not_mw0_of_legal hml h0
        · exact hs hsa
        · exact (ih d (by omega)).1 (j + 1) _ hnext' (by omega) (hall m hml)
  · -- 証拠の項目
    intro w hw e he hde hmw
    by_cases hub : unbounded ≤ e.2.1
    · exact unbounded_sound hw d e he hub hmw
    obtain ⟨hs, hr, hq, hrest⟩ := entry_facts hw he
    match d, hmw with
    | 0, hmw => exact not_mw0_of_legal hr hmw
    | 1, hmw =>
      rcases mw_succ.mp hmw with h0 | ⟨hsa, _⟩ | ⟨_, _, hall⟩
      · exact not_mw0_of_legal hr h0
      · exact hs hsa
      · exact not_mw0_of_side hq (hall _ hr)
    | d + 2, hmw =>
      rcases mw_succ.mp hmw with h0 | ⟨hsa, _⟩ | ⟨_, _, hall⟩
      · exact not_mw0_of_legal hr h0
      · exact hs hsa
      · have hq1 := hall _ hr
        rcases mw_succ.mp hq1 with h0 | ⟨_, c, hc, hcm⟩ | ⟨hne, _⟩
        · exact not_mw0_of_side hq h0
        · rcases hrest with h2 | ⟨_, hmr⟩ | hcov
          · omega
          · obtain ⟨_, j, hj, hlt⟩ := mainRef_facts hmr
            exact (ih (d + 1) (by omega)).1 j _ hj (by omega) hq1
          · have := hcov c hc
            simp only [hub, ite_false] at this
            have ⟨hA, hE⟩ := ih d (by omega)
            exact covers_sound this hA (hE w hw) (by omega) hcm
        · exact hne hq

/-! ## 手順前後の合流 -/

theorem longestOK_sound (hall : allNodesOK cx = true) {L : List Position}
    (hL : cx.main = L.toArray) (hLn : L.length = cx.n + 1) {nd : Node} {q : Position} {m : Move}
    {x : Nat} (h : longestOK cx nd q m x = true) :
    ∀ r ∈ q.legalMoves, r ≠ m → MateWithinM cx.a L x (q.play r) := by
  intro r hr hne
  unfold longestOK at h
  split at h
  · simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Array.any_eq_true,
      Bool.and_eq_true] at h
    rcases h r hr with heq | ⟨j, hj, hjr, hn⟩
    · exact absurd heq hne
    · exact nodeIsM_sound hall hL hLn hn
  · simp at h

theorem mergeOK_sound (hall : allNodesOK cx = true) {L : List Position}
    (hL : cx.main = L.toArray) (hLn : L.length = cx.n + 1) {choose} {k : Nat} :
    ∀ fuel i q steps, mergeOK cx choose k fuel i q steps = true →
      ∃ ms j q', j ≤ cx.n ∧ cx.main[j]? = some q' ∧ MergeLongest cx.a L (k - steps) q ms q' ∧
        steps + ms.length + (cx.n - j) = k := by
  intro fuel
  induction fuel with
  | zero => intro i q steps h; simp [mergeOK] at h
  | succ fuel ih =>
    intro i q steps h
    unfold mergeOK at h
    split at h
    · rename_i p j _
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨_, hj⟩, hle⟩, hk⟩ := h
      exact ⟨[], j, q, hle, hj, rfl, by simpa using hk⟩
    · rename_i nd _ _
      simp only [Bool.and_eq_true] at h
      obtain ⟨_, h⟩ := h
      split at h
      · rename_i m c _
        simp only [Bool.and_eq_true] at h
        obtain ⟨hlegal, hrest⟩ := h
        obtain ⟨ms, j, q', hle, hj, hr, hk⟩ := ih c (q.play m) (steps + 1) hrest
        have e : k - (steps + 1) = k - steps - 1 := by omega
        rw [e] at hr
        refine ⟨m :: ms, j, q', hle, hj, ⟨?_, hr⟩, by simp; omega⟩
        by_cases hs : q.side = cx.a
        · have : (q.side == cx.a) = true := by simpa using hs
          simp only [this, ite_true, Position.isCheck, List.contains_iff_mem] at hlegal
          simp [hs, hlegal]
        · have : (q.side == cx.a) = false := by simpa using hs
          simp only [this, Bool.false_eq_true, ite_false, Bool.and_eq_true, Position.isLegal,
            List.contains_iff_mem] at hlegal
          simp only [hs, ite_false]
          exact ⟨hlegal.1, longestOK_sound hall hL hLn hlegal.2⟩
      · simp at h
    · simp at h

theorem isInterposition_of {p : Position} {r : Move} (h : isInterpositionB p r = true) :
    IsInterposition p r := by
  unfold isInterpositionB at h
  unfold IsInterposition
  cases r with
  | drop k t => simp_all
  | normal s t pr => simp_all

/-! ## 本手順 -/

theorem lineOK_sound {choose attacker defender} (start : Position) (line : List Move)
    (hall : allNodesOK cx = true)
    (hmain : cx.main = (mainPositions start line).toArray) (hn : cx.n = line.length)
    (hW : ∀ d, MainLB cx d ∧ ∀ w, WOK cx w → EntryLB cx w d) :
    ∀ rest p ply, lineOK cx choose attacker defender p rest ply = true →
      LineOK cx.R cx.a (mainPositions start line) p rest := by
  have hlen : (mainPositions start line).length = cx.n + 1 := by
    rw [mainPositions_length, hn]
  intro rest
  induction rest with
  | nil =>
    intro p ply h
    simp only [lineOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨hs, hc⟩, hl⟩, hh⟩ := h
    exact ⟨hs, ⟨hc, hl⟩, hh⟩
  | cons m rest ih =>
    intro p ply h
    simp only [lineOK, Bool.and_eq_true] at h
    obtain ⟨hhere, hrest⟩ := h
    refine ⟨?_, ih _ _ hrest⟩
    by_cases hs : p.side = cx.a
    · have hs' : (p.side == cx.a) = true := by simpa using hs
      simp only [hs', ↓reduceIte] at hhere
      simp only [hs, ↓reduceIte]
      simp only [Bool.and_eq_true, Position.isCheck, List.contains_iff_mem,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hhere
      obtain ⟨hm, halt⟩ := hhere
      refine ⟨hm, fun c hc hne => ?_⟩
      rcases halt c hc with heq | hok
      · exact absurd heq hne
      · unfold altCheckOK at hok
        split at hok
        · exact Or.inl (noMate_sound hok _)
        · rename_i w _
          simp only [withinOK, Bool.and_eq_true] at hok
          have ⟨hA, hE⟩ := hW rest.length
          exact Or.inl (covers_sound hok.1 hA (hE w hok.2) (Nat.le_refl _))
        · rename_i i w _
          simp only [withinOK, Bool.and_eq_true] at hok
          obtain ⟨⟨hcov, hw⟩, hmerge⟩ := hok
          right; left
          have ⟨hA, hE⟩ := hW (rest.length - 1)
          refine ⟨covers_sound hcov hA (hE w hw) (Nat.le_refl _), ?_⟩
          have hL : cx.main = (mainPositions start line).toArray := hmain
          obtain ⟨ms, j, q', hle, hj, hr, hk⟩ :=
            mergeOK_sound hall hL (by rw [mainPositions_length, hn]) _ _ _ _ hmerge
          refine ⟨ms, j, by omega, ?_, by omega⟩
          have : (mainPositions start line)[j]? = some q' := by
            rw [hmain] at hj; simpa using hj
          rw [List.getD_eq_getElem?_getD, this]
          exact hr
        · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
          obtain ⟨⟨⟨hR, hk⟩, hc⟩, hl⟩ := hok
          exact Or.inr (Or.inr ⟨hR, List.length_eq_zero_iff.mp hk, hc, hl⟩)
        · simp at hok
    · have hs' : ¬ (p.side == cx.a) = true := by simpa using hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Position.isLegal, List.contains_iff_mem,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hhere
      simp only [hs, ↓reduceIte]
      obtain ⟨hm, halt⟩ := hhere
      refine ⟨hm, fun r hr hne => ?_⟩
      rcases halt r hr with heq | hok
      · exact absurd heq hne
      · unfold altReplyOK at hok
        split at hok
        · exact Or.inl (nodeIs_sound hall hok)
        · simp only [Bool.and_eq_true, Position.isCheck, List.contains_iff_mem, beq_iff_eq] at hok
          obtain ⟨⟨⟨hint, hcap⟩, hdst⟩, hnode⟩ := hok
          exact Or.inr ⟨isInterposition_of hint, _, hcap, hdst, nodeIs_sound hall hnode⟩
        · simp at hok

end

/-! ## 主定理 -/

/-- **健全性**: チェッカーが通れば、`start` から `line` は規約 `R` の意味で完全作。 -/
theorem checkCert_sound (start : Position) (line : List Move) (c : Cert) (R : Rules)
    (h : checkCert start line c R = true) : IsCompleteTsume start line R := by
  simp only [checkCert, Bool.and_eq_true] at h
  obtain ⟨hall, hline⟩ := h
  have hfacts := lineOK_facts _ _ _ hline
  have hW := within_main_sound start line rfl rfl hfacts
  exact lineOK_sound start line hall rfl rfl hW line start 0 hline

end Tsume
