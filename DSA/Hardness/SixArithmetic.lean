/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.SixOutput
public import DSA.Hardness.ThreeGaps
public import DSA.Hardness.ThreePaddingRepeat

@[expose] public section

/-!
# Absorbing the constant loss for six fixed heights
-/

namespace DSA.Hardness.Triples.ThreePadding

variable {M u L m D b : ℕ} {β γ : ℝ}

theorem six_bits (hM : 0 < M) : 0 < bits M ∧ bits M ≤ 2*side M := by
  have sm := side_ge hM
  have le := Three.bit_bound (by omega : 1 ≤ side M) (rows_eq M)
  exact ⟨Nat.clog_pos (by decide : 1 < 2) (by unfold rows; omega),le.trans (by omega)⟩

noncomputable def sixRepeat (β : ℝ) (b : ℕ) :=
  let t := ⌈5300 / fraction β 32 b⌉₊
  (2*t^2)/21 + 1

theorem sixRepeat_pos (β : ℝ) (b : ℕ) : 0 < sixRepeat β b := Nat.succ_pos _

theorem sixRepeat_large (hM : 0 < M) (hβ : 0 < β) (b : ℕ) :
    5300 ≤ fraction β 32 b * side (sixRepeat β b * M) := by
  have pos := fraction_pos hβ (by decide : 0 < 32) b
  rw [mul_comm,← div_le_iff₀ pos]
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  by_contra! h
  have le := (side_le_iff _ _).mp h.le
  have := (Nat.mul_le_mul_left 21 (Nat.le_mul_of_pos_right (sixRepeat β b) hM)).trans le
  dsimp only [sixRepeat] at this
  omega

theorem six_excess (hu : 0 < u) (hl : 0 < L) (le : L ≤ 2*u)
    (rows : m = 2*u^2) (large : 5300 ≤ γ*u)
    (loss : γ*m ≤ ((270*L*u*D+2650*L : ℕ) : ℝ)) :
    (1+γ/(540*48*u*L))*(48*m : ℕ) ≤ ((48*m+D : ℕ) : ℝ) := by
  have hh : (2:ℝ)*(2650*L) ≤ γ*m := by
    have mul := mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ (u : ℝ))
    have elt : (L : ℝ) ≤ 2*u := by exact_mod_cast le
    rw [rows]
    push_cast
    linarith
  push_cast at loss ⊢
  rw [add_mul,one_mul,add_le_add_iff_left,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end DSA.Hardness.Triples.ThreePadding
