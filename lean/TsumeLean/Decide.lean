import TsumeLean.Spec
import TsumeLean.FastMoves

/-!
# 規約の命題を直接判定する(小さな局面用)

`Spec.lean` の命題(`MateWithin`・`Transposes`・`IsCompleteTsume` など)に `Decidable` の
インスタンスを与えます。証拠も Rust も使わずに、仕様をそのまま全探索で評価するので、
`native_decide` で **`IsCompleteTsume` が成り立つことも、成り立たないことも**示せます
(`Examples/Clauses.lean` の条文ごとの正例・負例)。

探索は手数について指数的なので、数手の小さな局面に限って使います。実際の作品は
証拠のチェッカー(`Cert.lean`・`Soundness.lean`)で示します。

仕様の定義のうち、そのままでは判定できないのは `Transposes` の「合流する手順がある」
(長さに上限のない手のリストについての存在)だけです。手順の長さは `k` 以下に決まるので、
長さを固定した再帰の形 `MergeReach` に直し、同値であることを証明して使います。
ほかの定義は、展開して標準のインスタンス(有限リストの `∀`・`∃`、`∧`・`∨`・`¬`・`if`)を
組み合わせるだけです。仕様の条文を書き換えても(`ci/spec-mutants.sh` の変異)、
`Transposes` の「合流する手順がある」の形と、`MergeLongest` の各手が合法手であることを
変えない限り、このファイルはそのまま通ります。
-/

namespace Tsume
open Shogi

instance (p : Position) : Decidable (Mated p) := by unfold Mated; infer_instance

instance instDecMateWithin0 (a : Color) (p : Position) : Decidable (MateWithin a 0 p) := by
  rw [MateWithin]; infer_instance

instance instDecMateWithin (a : Color) : (n : Nat) → (p : Position) → Decidable (MateWithin a n p)
  | 0, p => instDecMateWithin0 a p
  | n + 1, p =>
    have := instDecMateWithin a n
    by rw [MateWithin]; infer_instance

instance (main : List Position) (n : Nat) (p : Position) : Decidable (OnMain main n p) := by
  unfold OnMain; infer_instance

instance instDecMateWithinM0 (a : Color) (main : List Position) (p : Position) :
    Decidable (MateWithinM a main 0 p) := by
  rw [MateWithinM]; infer_instance

instance instDecMateWithinM (a : Color) (main : List Position) :
    (n : Nat) → (p : Position) → Decidable (MateWithinM a main n p)
  | 0, p => instDecMateWithinM0 a main p
  | n + 1, p =>
    have := instDecMateWithinM a main n
    by rw [MateWithinM]; infer_instance

/-- 合流の手順の 1 手の条件。`MergeLongest` の 1 手分をそのまま使う(仕様の変異でも同じ形を保つ)。 -/
def MergeStep (a : Color) (main : List Position) (d : Nat) (p : Position) (m : Move) : Prop :=
  MergeLongest a main d p [m] (p.play m)

instance (a main d p m) : Decidable (MergeStep a main d p m) := by
  unfold MergeStep; rw [MergeLongest, MergeLongest]; infer_instance

/-- 長さ `l` の合流の手順がある。手は合法手に限られるので、有限の探索で判定できる。 -/
def MergeReach (a : Color) (main : List Position) : Nat → Nat → Position → Position → Prop
  | 0, _, p, q => p = q
  | l + 1, d, p, q => ∃ m ∈ p.legalMoves, MergeStep a main d p m ∧ MergeReach a main l (d - 1) (p.play m) q

instance instDecMergeReach (a : Color) (main : List Position) :
    (l d : Nat) → (p q : Position) → Decidable (MergeReach a main l d p q)
  | 0, d, p, q => by rw [MergeReach]; infer_instance
  | l + 1, d, p, q =>
    have := instDecMergeReach a main l
    by rw [MergeReach]; infer_instance

theorem checks_sub_legal {p : Position} {m : Move} (h : m ∈ p.checks) : m ∈ p.legalMoves := by
  unfold Position.checks at h; exact (List.mem_filter.mp h).1

theorem mergeLongest_iff_step (a main d p m ms q) :
    MergeLongest a main d p (m :: ms) q ↔ MergeStep a main d p m ∧ MergeLongest a main (d - 1) (p.play m) ms q := by
  unfold MergeStep
  rw [MergeLongest, MergeLongest, MergeLongest]
  simp

theorem mem_of_step {a main d p m} (h : MergeStep a main d p m) : m ∈ p.legalMoves := by
  unfold MergeStep at h
  rw [MergeLongest] at h
  split at h
  · exact checks_sub_legal h.1
  · exact h.1.1

theorem mergeReach_iff (a : Color) (main : List Position) :
    ∀ l d p q, MergeReach a main l d p q ↔ ∃ ms, ms.length = l ∧ MergeLongest a main d p ms q
  | 0, d, p, q => by
    rw [MergeReach]
    constructor
    · intro h; exact ⟨[], rfl, by rw [MergeLongest]; exact h⟩
    · rintro ⟨ms, hl, h⟩
      match ms, hl with
      | [], _ => rw [MergeLongest] at h; exact h
  | l + 1, d, p, q => by
    rw [MergeReach]
    constructor
    · rintro ⟨m, _, hs, hr⟩
      obtain ⟨ms, hl, h⟩ := (mergeReach_iff a main l (d - 1) (p.play m) q).mp hr
      exact ⟨m :: ms, by simp [hl], (mergeLongest_iff_step ..).mpr ⟨hs, h⟩⟩
    · rintro ⟨ms, hl, h⟩
      match ms, hl with
      | m :: ms, hl =>
        obtain ⟨hs, h⟩ := (mergeLongest_iff_step ..).mp h
        exact ⟨m, mem_of_step hs, hs, (mergeReach_iff a main l (d - 1) (p.play m) q).mpr ⟨ms, by simpa using hl, h⟩⟩

/-- `Transposes` の「合流する手順がある」の部分を、長さを決めた探索に直したもの。 -/
theorem merge_exists_iff (a : Color) (main : List Position) (k : Nat) (q : Position) :
    (∃ ms j, j < main.length ∧ MergeLongest a main k q ms (main.getD j default) ∧
        ms.length + (main.length - 1 - j) = k) ↔
    (∃ j, j < main.length ∧ main.length - 1 - j ≤ k ∧
        MergeReach a main (k - (main.length - 1 - j)) k q (main.getD j default)) := by
  constructor
  · rintro ⟨ms, j, hj, h, hl⟩
    refine ⟨j, hj, by omega, (mergeReach_iff ..).mpr ⟨ms, by omega, h⟩⟩
  · rintro ⟨j, hj, hle, h⟩
    obtain ⟨ms, hl, h⟩ := (mergeReach_iff ..).mp h
    exact ⟨ms, j, hj, h, by omega⟩

instance (a : Color) (main : List Position) (k : Nat) (q : Position) : Decidable (Transposes a main k q) := by
  unfold Transposes
  rw [merge_exists_iff]
  infer_instance

instance (p : Position) (r : Move) : Decidable (IsInterposition p r) := by
  unfold IsInterposition; cases r <;> infer_instance

instance (a : Color) (k : Nat) (p : Position) (r : Move) : Decidable (Futile a k p r) := by
  unfold Futile; infer_instance

instance instDecLineOK (R : Rules) (a : Color) (main : List Position) :
    (p : Position) → (line : List Move) → Decidable (LineOK R a main p line)
  | p, [] => by rw [LineOK]; infer_instance
  | p, m :: rest =>
    have := instDecLineOK R a main (p.play m) rest
    by rw [LineOK]; infer_instance

instance (start : Position) (line : List Move) (R : Rules) : Decidable (IsCompleteTsume start line R) := by
  unfold IsCompleteTsume; infer_instance

end Tsume
