/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFillPromise
public import DSA.Hardness.WireFacts

@[expose] public section

/-!
# A separating language for the constant-load family

The comparison procedures are unchanged by the unit jobs. The
threshold and peak refer to the unfilled instance, which has
exactly the same feasible heights.
-/

namespace DSA.Hardness.Wire.Fill
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

theorem tests_value {v : Query → Ratio}
    (good : ∀ x : Query, ∀ hx : Valid x, 0 < (v x).2 ∧
      ValueEstimate (read x.2.2 hx.proper) (1+1/(x.1 : ℝ)) (value (v x))) :
    TestsFor Separates encRatio v := by
  refine ⟨_,poly_valueTest,?_⟩
  intro x hx
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := good x hx
  have eq : valueTest x (v x) = true ↔ value (v x) ≤ (1+1/(x.1 : ℝ))*x.2.1 :=
    checkValue_iff hx.positive _ _ pos
  exact ⟨fun h => eq.mpr (bound _ h),fun h => ⟨y,fit.mono (eq.mp h)⟩⟩

theorem tests_placement {y : Query → List Ratio}
    (good : ∀ x : Query, ∀ hx : Valid x, (∀ v ∈ y x, 0 < v.2) ∧
      ∃ H, (read x.2.2 hx.proper).Approx (1+1/(x.1 : ℝ)) (placement x.2.2 (y x)) H) :
    TestsFor Separates encPlacement y := by
  refine ⟨_,poly_placementTest,?_⟩
  intro x hx
  obtain ⟨pos,H,fit,bound⟩ := good x hx
  have eq : placementTest x (y x) = true ↔ ∀ i, placement x.2.2 (y x) i +
      (read x.2.2 hx.proper).height i ≤ (1+1/(x.1 : ℝ))*x.2.1 := by
    simpa only [placementTest,read,Rat.cast_natCast] using
      checkPlacement_iff hx.positive x.2.1 x.2.2 (y x) pos
  constructor
  · intro h
    exact eq.mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.2.2 (y x),?_,fit.bottom,eq.mp h,fit.sep⟩
    positivity

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem reduction {A : Set Query} (sep : Separates A) (φ : CNF ℕ) :
    let C := multiplier L p b
    let x := reduce f C φ
    Valid x ∧ (φ.Satisfiable ↔ x ∈ A) ∧ inputSize φ ≤ scale C x ∧ scale C x < 2*inputSize φ := by
  intro C x
  obtain ⟨bound,_,lo,hi,call⟩ := h.call φ
  have valid : Valid x := schedule_valid (f φ) call.positive call.peak_bound
  have gap := h.gap φ
  have same := feasible (f φ) valid.proper
  refine ⟨valid,⟨?_,?_⟩,lo,hi⟩
  · intro yes
    obtain ⟨_,hp⟩ := gap.accept yes
    exact (sep x valid).1 ((same _).mpr ⟨_,hp⟩)
  · intro acc
    by_contra no
    have feas := (same _).mp ((sep x valid).2 acc)
    obtain ⟨hc,large⟩ := multiplier_spec L p h.positive
    rw [min_eq_left (show (b : ℝ) ≤ 1/2 by simpa using (Rat.cast_le (K := ℝ)).mpr h.half)] at large
    have low := peak_low (f φ)
    have diff := (DSA.Hardness.separation (show 2 ≤ inputSize φ from le_max_left _ _)
      low bound.2 hc large).2
    have strict := mul_lt_mul_of_pos_right (add_lt_add_right diff 1)
      (Nat.cast_pos.mpr (by omega : 0 < ClauseInput.peak (f φ)) : (0 : ℝ) < _)
    exact (not_lt_of_ge (gap.reject no _ feas)) strict

end DSA.Hardness.Wire.Fill
