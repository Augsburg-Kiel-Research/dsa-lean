/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireSource

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-- Size measure for the SAT lower bound. On the image of the
reduction it lies between the padded clause count and twice that count. -/
def scale (C : ℕ) (x : Query) : ℕ := 2^(x.1/C)

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

theorem reduction (h : GapMap f L p b) {A : Set Query} (sep : Separates A) (φ : CNF ℕ) :
    let C := multiplier L p b
    let x := reduce f C φ
    Valid x ∧ (φ.Satisfiable ↔ x ∈ A) ∧ inputSize φ ≤ scale C x ∧ scale C x < 2*inputSize φ := by
  intro C x
  obtain ⟨bound,_,lo,hi,call⟩ := h.call φ
  have printed := schedule_correct (f φ)
  have valid : Valid x := printed.valid (dimensions _) call.positive call.peak_bound
  have gap := h.gap φ
  refine ⟨valid,⟨?_,?_⟩,lo,hi⟩
  · intro yes
    obtain ⟨_,hp⟩ := gap.accept yes
    exact (sep x valid).1 ((printed.feasible valid.proper _).mpr ⟨_,hp⟩)
  · intro acc
    by_contra no
    have feas := (printed.feasible valid.proper _).mp ((sep x valid).2 acc)
    obtain ⟨hc,large⟩ := multiplier_spec L p h.positive
    rw [min_eq_left (show (b : ℝ) ≤ 1/2 by simpa using (Rat.cast_le (K := ℝ)).mpr h.half)] at large
    have low := peak_low (f φ)
    have diff := (DSA.Hardness.separation (show 2 ≤ inputSize φ from le_max_left _ _)
      low bound.2 hc large).2
    have strict := mul_lt_mul_of_pos_right (add_lt_add_right diff 1)
      (Nat.cast_pos.mpr (by omega : 0 < ClauseInput.peak (f φ)) : (0 : ℝ) < _)
    exact (not_lt_of_ge (gap.reject no _ feas)) strict

end DSA.Hardness.Wire
