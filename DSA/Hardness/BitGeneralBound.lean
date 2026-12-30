/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitCompositionClock
public import DSA.Hardness.TimeTransferExclusions

@[expose] public section

/-!
# Uniform clocks for reduction, one call, and comparison

The input parameter and the encoded length bound a common budget.
A fixed polynomial overhead in this budget multiplies the exponent
by a constant and only changes the degree of the length factor.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM TimeTransfer

noncomputable def factor (x : ℝ) : ℕ := ⌈(2 : ℝ)^|x|⌉₊
noncomputable def budget (x : ℝ) (n : ℕ) := factor x * (n+2)
noncomputable def clock (c d : ℕ) (h : ℕ → ℝ) : Time :=
  fun S n => c * (budget (h S) n + 1)^d

theorem factor_one (x : ℝ) : 1 ≤ factor x := by
  exact_mod_cast (Real.one_le_rpow one_le_two (abs_nonneg x)).trans (Nat.le_ceil _)

theorem length_le_budget (x : ℝ) (n : ℕ) : n ≤ budget x n :=
  (Nat.le_add_right n 2).trans (Nat.le_mul_of_pos_left _ (factor_one x))

theorem factor_le_budget (x : ℝ) (n : ℕ) : factor x ≤ budget x n :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem budget_bound (x : ℝ) (n : ℕ) :
    (budget x n : ℝ) + 1 ≤ 2^|x| * ((n:ℝ)+2)^3 := by
  let R := (2:ℝ)^|x|
  let N := (n:ℝ)+2
  have one : 1 ≤ R := Real.one_le_rpow one_le_two (abs_nonneg _)
  have hn : 2 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have lo : 1 ≤ (budget x n : ℝ) := by
    exact_mod_cast (factor_one x).trans (factor_le_budget x n)
  have upper : (factor x : ℝ) ≤ R * N := calc
    _ ≤ R + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans one)).le
    _ ≤ R * 2 := by rw [mul_two]; exact add_le_add le_rfl one
    _ ≤ R * N := mul_le_mul_of_nonneg_left hn (zero_le_one.trans one)
  have ub : (budget x n : ℝ) ≤ R * N * N := by
    simp only [budget,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right upper (by positivity)
  calc
    _ ≤ (budget x n : ℝ) * 2 := by rw [mul_two]; exact add_le_add le_rfl lo
    _ ≤ R * N * N * N := mul_le_mul ub hn zero_le_two (by positivity)
    _ = _ := by change R * N * N * N = R * N^3; ring

theorem clock_bound_exp (c d : ℕ) (h : ℕ → ℝ) :
    HasExponent (clock c d h) (fun S => (d : ℝ)*|h S|) := by
  refine ⟨c+3*d, fun S n => ?_⟩
  have hc : (c:ℝ) ≤ ((n:ℝ)+2)^c := by
    exact_mod_cast (Nat.lt_two_pow_self (n := c)).le.trans
      (Nat.pow_le_pow_left (Nat.le_add_left 2 n) c)
  simp only [clock,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) (budget_bound (h S) n) d)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,← pow_mul, mul_comm (d:ℝ),Real.rpow_mul zero_le_two,Real.rpow_natCast,
    pow_add, mul_left_comm]

end DSA.Hardness.Bit
