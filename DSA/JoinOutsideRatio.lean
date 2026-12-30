/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOneSlot
public import DSA.SmallOrder

@[expose] public section

/-!
# Error budget at an arbitrary common slot

With the order q from the pointwise small-request theorem, the
boxing error itself can serve as the grouping width w. This
absorbs the subsequent row rounding at the same exponent.
-/

namespace DSA.Join.Pivot
open Box Box.Algorithm Box.Fine

variable {L h : ℚ}

theorem outside_width (hh : 0 < h) (hl : h ≤ L) :
    let q := chooseOrder (level L h)
    let B := height q h
    let A := excess L h
    0 < A ∧ B ≤ A ∧ (L+A)*B ≤ A^2 := by
  let k := level L h
  let q := chooseOrder k
  let B := height q h
  let A := excess L h
  have hp := order_ge_two k
  have hq : (1:ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by unfold q; omega)
  have hL := hh.trans_le hl
  have hB := height_pos hp hh
  have hA : 0 < A := by
    change 0 < 10^27*L/(q:ℚ)^3
    positivity
  have he : A*(q:ℚ)^3 = 10^27*L := div_mul_cancel₀ _ (by positivity)
  have h₁ : (q:ℚ)^11 * logs q ^ 4 * h ≤ 524288*L := (order_ratio hh hl).2
  have hx : B = 2*(q:ℚ)^4*h := by simp [B,height,block]
  have h₂ : (q:ℚ)^6 * B ≤ 1048576*L := by
    have hu : (q:ℚ)^10 ≤ q^11 := by
      exact pow_le_pow_right₀ hq (by decide)
    have hv : (q:ℚ)^10 ≤ (q:ℚ)^11 * logs q ^ 4 := hu.trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (logs_one _)))
    rw [hx]
    linarith [mul_le_mul_of_nonneg_right hv hh.le]
  have h₃ : B ≤ A := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < (q:ℚ)^3 by positivity)
    rw [he]
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide : 3 ≤ 6)) hB.le
    change B * (q:ℚ)^3 ≤ B * (q:ℚ)^6 at ha
    linarith
  have h₄ : A ≤ 10^27 * L := by
    rw [← he]
    exact le_mul_of_one_le_right hA.le (one_le_pow₀ hq)
  refine ⟨hA,h₃,?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (q:ℚ)^6 by positivity)
  calc
    (L+A)*B*(q:ℚ)^6 = (L+A)*((q:ℚ)^6*B) := by ring
    _ ≤ (L+10^27*L)*(1048576*L) := mul_le_mul (add_le_add_right h₄ _) h₂
      (mul_nonneg (by positivity) hB.le) (by positivity)
    _ ≤ (10^27*L)^2 := by linarith [sq_nonneg L]
    _ = A^2*(q:ℚ)^6 := by rw [← he]; ring

theorem outside_order (hh : 0 < h) (hl : h ≤ L) :
    (10*excess L h)^11 ≤ (10^28)^11 * h^3 * (level L h + 1)^12 * L^8 := by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (excess_eleventh hh hl)
    (by norm_num : (0:ℚ) ≤ 10^11)).trans_eq (by ring)

end DSA.Join.Pivot
