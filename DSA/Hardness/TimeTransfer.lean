/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Substituting the accuracy denominator in running times

The logarithm is binary. The size S is measured before the reduction.
We use the real exponential parameter at all denominators, including
those that are not multiples of C. On the chosen inputs it equals the
integer power of two in exponent_bounds.
-/

namespace DSA.Hardness.TimeTransfer

open Filter Asymptotics
noncomputable section

def denom (C S : ℕ) := C * Nat.clog 2 S
def lg (S : ℕ) := Real.log S / Real.log 2
def X (C d : ℕ) := (2 : ℝ)^((d : ℝ) / C)
def power (p : ℝ) (S : ℕ) := (S : ℝ)^p
def quasi (p : ℝ) (S : ℕ) := (lg S)^p
def scaled (a : ℝ) (S : ℕ) := (S : ℝ) / quasi a S
def parameter (C : ℕ) (a : ℝ) (d : ℕ) := X C d / (d : ℝ)^a

variable {C S : ℕ} {a p : ℝ}

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem lg_one (hS : 2 ≤ S) : 1 ≤ lg S := by
  rw [lg,le_div_iff₀ log_two_pos,one_mul]
  exact Real.log_le_log zero_lt_two (by exact_mod_cast hS)

theorem exp_lg (hS : 0 < S) : (2 : ℝ)^(lg S) = S := by
  rw [lg,Real.rpow_def_of_pos zero_lt_two,mul_comm,div_mul_cancel₀ _ log_two_pos.ne',
    Real.exp_log (Nat.cast_pos.mpr hS)]

theorem log_bounds (hS : 2 ≤ S) :
    lg S ≤ Nat.clog 2 S ∧ (Nat.clog 2 S : ℝ) ≤ 2*lg S := by
  have pos : 0 < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < Nat.clog 2 S := Nat.clog_pos (by decide : 1 < 2) hS
  have high : (2 : ℝ)^(Nat.clog 2 S - 1) ≤ S := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self 2 hS).le
  have low : (S : ℝ) ≤ 2^Nat.clog 2 S := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) S
  constructor
  · rw [lg,div_le_iff₀ log_two_pos,← Real.log_pow]
    exact Real.log_le_log pos low
  · have h : ((Nat.clog 2 S - 1 : ℕ) : ℝ) ≤ lg S := by
      rw [lg,le_div_iff₀ log_two_pos,← Real.log_pow]
      exact Real.log_le_log (by positivity) high
    rw [Nat.cast_sub hc,Nat.cast_one] at h
    linarith [lg_one hS]

theorem tends (hC : 0 < C) : Tendsto (denom C) atTop atTop := by
  apply tendsto_atTop.mpr
  intro d
  filter_upwards [eventually_ge_atTop (2^d+1 : ℕ)] with S hS
  have hc : d < Nat.clog 2 S := by
    by_contra! h
    have := (Nat.le_pow_clog (by decide : 1 < 2) S).trans
      (Nat.pow_le_pow_right (by decide) h)
    omega
  exact hc.le.trans (Nat.le_mul_of_pos_left _ hC)

theorem denom_bounds (C : ℕ) (hS : 2 ≤ S) :
    C*lg S ≤ (denom C S : ℝ) ∧ (denom C S : ℝ) ≤ (2*C)*lg S := by
  rw [denom,Nat.cast_mul]
  obtain ⟨hl,hu⟩ := log_bounds hS
  refine ⟨mul_le_mul_of_nonneg_left hl (by positivity),?_⟩
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem X_eq (hC : 0 < C) (S : ℕ) :
    X C (denom C S) = (2 : ℝ)^Nat.clog 2 S := by
  rw [X,denom,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hC.ne'),
    Real.rpow_natCast]

theorem X_bounds (hC : 0 < C) (hS : 2 ≤ S) :
    (S : ℝ) ≤ X C (denom C S) ∧ X C (denom C S) < 2*S := by
  rw [X_eq hC]
  obtain ⟨_,e,hl,hu⟩ := exponent_bounds hS hC
  rw [e] at hl hu
  exact_mod_cast And.intro hl hu

theorem parameter_bounds (hC : 0 < C) (hS : 2 ≤ S) (ha : 0 ≤ a) :
    scaled a S / (2*(C : ℝ))^a ≤ parameter C a (denom C S) ∧
    parameter C a (denom C S) < 2*scaled a S / (C : ℝ)^a := by
  have hl : 0 < lg S := zero_lt_one.trans_le (lg_one hS)
  have hc : 0 < (C : ℝ) := Nat.cast_pos.mpr hC
  obtain ⟨dl,du⟩ := denom_bounds C hS
  obtain ⟨xl,xu⟩ := X_bounds hC hS
  have hd := (mul_pos hc hl).trans_le dl
  unfold parameter scaled quasi
  constructor
  · rw [← div_mul_eq_div_div]
    refine le_trans ?_ (div_le_div_of_nonneg_right xl (Real.rpow_nonneg hd.le a))
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    rw [mul_comm,← Real.mul_rpow (by positivity) hl.le]
    exact Real.rpow_le_rpow hd.le du ha
  · rw [← mul_div_assoc,← div_mul_eq_div_div]
    apply lt_of_lt_of_le (div_lt_div_of_pos_right xu (Real.rpow_pos_of_pos hd a))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_comm,← Real.mul_rpow hc.le hl.le]
    exact Real.rpow_le_rpow (by positivity) dl ha

end
end DSA.Hardness.TimeTransfer
