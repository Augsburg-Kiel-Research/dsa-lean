/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.BasicFill
public import DSA.Hardness.Exponent

@[expose] public section

/-!
# One call on the explicit instance

The source hypothesis is stated on the formula entering the reduction.
It has at most a prescribed polynomial number of clauses and the stated
gap in the No case. The bound on the peak may use any exponent A,
including A = 2 for sufficiently large near-linear source outputs.
-/

namespace DSA.Hardness.Triples.Basic

variable {M V b S A C : ℕ} {F : Formula M V} (hM : 0 < M) {β : ℝ} {Y : Prop}

include hM in
theorem peak_lower : 2 ≤ peak M :=
  (peak_bounds (scale hM).size (scale hM).bits (scale hM).peak).2.1

include hM in
theorem peak_upper (hS : 2 ≤ S) (hsize : M ≤ S^A) : peak M ≤ S^(23+A+A) :=
  polynomial_peak hS hsize (row_bounds hM).2 (scale hM).size (scale hM).bits (scale hM).peak

/-- The arithmetic test on rational placements never compares reals.
The declared output height can have slack above the actual top job. -/
theorem one_call (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hS : 2 ≤ S) (hs : peak M ≤ S^A) (hc : A < C)
    (hgap : (A : ℝ) < C * (fraction β 63 b / 15120)) :
    let d := C * Nat.clog 2 S
    let P := output F hM
    0 < d ∧ peak M ≤ 2^d ∧ S ≤ 2^(d/C) ∧ 2^(d/C) < 2*S ∧
    1 / (d : ℝ) < (fraction β 63 b / 15120) / (Real.log (peak M) / Real.log 2) ∧
    (∀ y H, P.input.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * peak M ↔ Y)) ∧
    (∀ (p : _ → ℤ) (q : _ → ℕ), (∀ i, 0 < q i) → ∀ H,
      P.input.Approx (1 + 1 / (d : ℝ)) (fun i => (p i : ℝ) / q i) H →
      ((∀ i, (d : ℤ) * p i ≤ (((d : ℤ) + 1) * peak M - (d : ℤ) * P.height i) * q i) ↔ Y)) := by
  have yes' : Y → (output F hM).input.Feasible (peak M) :=
    fun h => (feasible_iff hM).mpr (hy h)
  have no' := fun h => gap hM hb hβ (hn h)
  obtain ⟨hd,hk,hl,hu,sep,de⟩ :=
    transfer hS (peak_lower hM) hs hc hgap (exact_peak F hM) yes' no'
  refine ⟨hd,hk,hl,hu,sep,?_,fun _ _ hq _ hf => ?_⟩
  · intro y H hout
    simpa only [exact_peak, Rat.cast_natCast] using de y H hout
  · exact integer_decision hd (peak_lower hM) sep (exact_peak F hM) yes' no'
      (output F hM).integral hq hf

theorem filled_call (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hS : 2 ≤ S) (hs : peak M ≤ S^A) (hc : A < C)
    (hgap : (A : ℝ) < C * (fraction β 63 b / 15120)) :
    let d := C * Nat.clog 2 S
    ∀ y H, (filled F hM).input.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * peak M ↔ Y) := by
  obtain ⟨hp,_,he,_⟩ := constant_load F hM
  have yes' : Y → (filled F hM).input.Feasible (peak M) :=
    fun h => (he _).mpr ((feasible_iff hM).mpr (hy h))
  have no' := fun h T hf => gap hM hb hβ (hn h) T ((he _).mp hf)
  obtain ⟨_,_,_,_,_,de⟩ := transfer hS (peak_lower hM) hs hc hgap hp yes' no'
  simpa only [hp, Rat.cast_natCast] using de

end DSA.Hardness.Triples.Basic
