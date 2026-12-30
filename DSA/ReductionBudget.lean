/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionObjects

@[expose] public section

/-!
# Room for rounding the additional tiny requests

The peak normalization fixes the boxes. The trial normalization can make
further requests tiny. Rounding just these requests in geometric classes
uses at most the same additive allowance as the boxes.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address
open Reserve.Scales (w w_pos)

variable {D : ℕ}

def extraCost (D : ℕ) :=
  (1 + (Fintype.card (Shared D) : ℚ)) * (tiny D * (1+error D/16) / (error D/16))

theorem extra_le (hd : 1024 ≤ D) : extraCost D ≤ roundingCost D := by
  have ht := tau_pos hd
  have ht' := tau_small hd
  have he := error_pos hd
  have hb : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have he' : error D ≤ 1 := (error_le hd).trans
    ((div_le_one hb).mpr (by exact_mod_cast (show 1 ≤ D by omega)))
  apply le_trans _ (le_add_of_nonneg_left (by positivity) :
    (1+(Fintype.card (Shared D):ℚ))*tau D ^ 18 ≤ roundingCost D)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity),show tiny D = tau D ^ 40 by simp [tiny,tinyDen,tau],
    show 40 = 18+22 by decide,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul (pow_le_pow_of_le_one ht.le (tau_le_one hd) (by decide : 2 ≤ 22))
    (show 1+error D/16 ≤ 2 by linarith) (by positivity) (by positivity)).trans
  nlinarith [tau_le hd]

theorem total_le (hd : 1024 ≤ D) (c : Shared D) {v : ℚ}
    (hv : v ≤ rankedLimit c) :
    (1+error D/16) * (v + (if none = c then 5/(2*D:ℚ) else 0)) +
      extraCost D + roundingCost D ≤ Address.budget c := by
  have he := error_pos hd
  have hp : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  have h1 : error D ≤ 1 := (error_le hd).trans
    ((div_le_one hp).mpr (by exact_mod_cast (show 1 ≤ D by omega)))
  have hc : roundingCost D ≤ error D * w (base D) (D+1) / 50 :=
    box_slack hd (by rw [shared_count]; exact destinations_pos _ _) (shared_count D).le
  have hec := extra_le hd
  cases c with
  | none =>
    rw [ite_eq_left rfl,budget,overflow]
    change v ≤ 37/D at hv
    have hu := (mul_le_of_le_one_right he.le (width_le_one hd (D+1))).trans (error_le hd)
    apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left hv _)
      (by positivity : 0 ≤ 1+error D/16)) hec) le_rfl)
    have h := mul_le_mul_of_nonneg_right (show 1+error D/16 ≤ 2 by linarith)
      (show 0 ≤ 37/(D:ℚ) + 5/(2*D:ℚ) by positivity)
    simp only [div_eq_mul_inv,mul_inv_rev] at hu hc h ⊢
    linarith [inv_pos.mpr hp]
  | some c =>
    simp only [reduceCtorEq,↓reduceIte,add_zero,budget]
    change v ≤ (1+error D/8)*cellWidth c at hv
    have hw := (w_pos (scale_pos_base hd) (D+1)).trans_le (finest_le hd c)
    have hh := mul_le_mul_of_nonneg_left (finest_le hd c) he.le
    have hh' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.le h1) hw.le
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+error D/16),
      mul_pos he hw]

end DSA.Reduction
