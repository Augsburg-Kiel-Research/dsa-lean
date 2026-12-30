/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatBoxes
public import DSA.Root

@[expose] public section

/-!
# Finishing the budget estimates

At the finest level even a full box is eligible. Grouping and integral
rounding together use at most a fiftieth of the slack of that cell.
The spare overflow also covers all restoration charges.
-/

namespace DSA.Parameters.Trial
open Finset Reserve.Scales DSA.Time DSA.Sweep.Seats

variable {D m : ℕ}

theorem scale_pos_base (hd : 1024 ≤ D) : 0 < base D :=
  lt_of_lt_of_le (by omega) (base_large hd)

theorem width_le_one (hd : 1024 ≤ D) (j : ℕ) : w (base D) j ≤ 1 :=
  (div_le_one (by exact_mod_cast count_pos (scale_pos_base hd) j)).mpr
    (by exact_mod_cast count_pos (scale_pos_base hd) j)

theorem tau_le_one (hd : 1024 ≤ D) : tau D ≤ 1 := by
  have hh : (1:ℚ) ≤ precision D (base D) := by
    exact_mod_cast precision_pos D (scale_pos_base hd)
  exact (div_le_one (zero_lt_one.trans_le hh)).mpr hh

theorem tau_le_finest (hd : 1024 ≤ D) : tau D ≤ w (base D) (D+1) := by
  have hp := count_pos (scale_pos_base hd) (D+1)
  have he : count (base D) (D+1) ≤ precision D (base D) := by
    unfold precision
    apply le_trans _ (Nat.le_mul_of_pos_right _ (destinations_pos _ _))
    exact Nat.le_mul_of_pos_left _ (by have := scale_pos_base hd; positivity)
  exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast he)

theorem box_smallest (hd : 1024 ≤ D) :
    tau D ^ 18 ≤ β (base D) * w (base D) (D+1) := by
  have ht := tau_pos hd
  have he : tau D ≤ 1 / base D := by linarith [tau_le hd,show error D = 1 / base D from rfl]
  rw [show 18 = 15 + 3 from rfl, pow_add, β,← one_pow (M := ℚ) 15,← div_pow]
  exact mul_le_mul (pow_le_pow_left₀ ht.le he 15)
    ((pow_le_of_le_one ht.le (tau_le_one hd) (by decide : 3 ≠ 0)).trans (tau_le_finest hd))
    (by positivity) (by positivity)

theorem tiny_box (hd : 1024 ≤ D) : tiny D ≤ tau D ^ 18 := by
  have he : tiny D = tau D ^ 40 := by simp [tiny,tinyDen,tau]
  rw [he]
  exact pow_le_pow_of_le_one (tau_pos hd).le (tau_le_one hd) (by decide)

theorem box_band (hd : 1024 ≤ D) : tau D ^ 18 < band (base D) (D+1) := by
  have hs := scale_pos_base hd
  have hh : (1:ℚ) ≤ base D := by exact_mod_cast hs
  have hb : β (base D) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hh)
  unfold band
  exact (box_smallest hd).trans_lt (mul_lt_mul_of_pos_right (by linarith) (w_pos hs _))

theorem box_slack (hd : 1024 ≤ D) (hm : 1 ≤ m) (hm' : m ≤ destinations D (base D)) :
    10*m*tau D + (1+(m:ℚ))*tau D ^ 18 ≤ error D * w (base D) (D+1) / 50 := by
  have ht := tau_pos hd
  have hs := scale_pos_base hd
  have hp := count_pos hs (D+1)
  have hn := destinations_pos D (base D)
  have h₁ : (1:ℚ) ≤ m := by exact_mod_cast hm
  have h₂ : (m:ℚ) ≤ destinations D (base D) := by exact_mod_cast hm'
  have h₃ : (1:ℚ) ≤ base D := by exact_mod_cast hs
  calc
    _ ≤ 12 * destinations D (base D) * tau D := by
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_of_le_one ht.le (tau_le_one hd) (by decide : 18 ≠ 0))
        (by positivity : 0 ≤ 1 + (m:ℚ))
      linarith [mul_le_mul_of_nonneg_right h₁ ht.le,mul_le_mul_of_nonneg_right h₂ ht.le]
    _ ≤ _ := by
      unfold tau precision error w
      push_cast
      field_simp
      linarith

theorem finish_cell (hd : 1024 ≤ D) {u v c : ℚ}
    (hu : w (base D) (D+1) ≤ u)
    (hv : v ≤ (1 + error D / 8)*u)
    (hc : c ≤ error D * w (base D) (D+1) / 50) :
    v + c ≤ (1+error D)*u := by
  have hp := error_pos hd
  have hw := w_pos (scale_pos_base hd) (D+1)
  linarith [mul_le_mul_of_nonneg_left hu hp.le,mul_pos hp hw]

theorem finish_overflow (hd : 1024 ≤ D) {v c : ℚ}
    (hv : v ≤ 37/D) (hc : c ≤ error D * w (base D) (D+1) / 50) :
    v + 5/(2*D:ℚ) + c ≤ 40/D := by
  have he := (mul_le_of_le_one_right (error_pos hd).le (width_le_one hd (D+1))).trans (error_le hd)
  have hp : (0:ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  calc
    _ ≤ 37/D + 5/(2*D:ℚ) + (1/D)/50 := add_le_add (add_le_add hv le_rfl)
      (hc.trans (div_le_div_of_nonneg_right he (by norm_num)))
    _ ≤ _ := by field_simp; norm_num

end DSA.Parameters.Trial
