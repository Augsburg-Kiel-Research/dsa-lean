/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallTheorem

@[expose] public section

/-!
# Computing a bounded unary order

The formula for q uses binary arithmetic on the bit length. Truncating
the output at twice the input length leaves it unchanged on instances.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (chooseOrder order_le)
open DSA.Box.Sharp (tallest tallest_time)
open DSA.Box.Algorithm (level)

theorem chooseOrder_time : ComputableInPolyTime chooseOrder encUnary encNat := by
  have hl := log_time.comp (unary_to_binary.comp unary_succ)
  have he := unary_mul' (const 4) hl
  exact binary_pow' (const 2) (unary_add' (const 1) (unary_div' (unary_sub' id' he) (const 11)))

def order (xs : List Row) := min (2*xs.length) (chooseOrder (level (peak xs) (tallest xs)))

theorem order_time : ComputableInPolyTime order (encList rowCode) encUnary := by
  have hk := level_time.comp (peak_time.prod tallest_time)
  exact binary_min_unary' (unary_mul' (const 2) (length rowCode)) (chooseOrder_time.comp hk)

variable {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n))

theorem peak_bound : X.peak ≤ n * tallest (rows X) := by
  have hh := tallest_pos X
  apply X.peak_le
  intro t
  apply (Finset.sum_le_card_nsmul (X.live t) X.height (tallest (rows X))
    (fun i _ => height_le_tallest X i)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Finset.card_le_univ (X.live t)).trans_eq (Fintype.card_fin n)) hh.le

theorem order_eq :
    order (rows X) = chooseOrder (level X.peak (tallest (rows X))) := by
  let h := tallest (rows X)
  let k := level X.peak h
  have hh := tallest_pos X
  have hd : 1 ≤ X.peak / h := (one_le_div hh).mpr (tallest_le_peak X)
  have hn : 1 ≤ ⌊X.peak / h⌋₊ := Nat.le_floor (by simpa using hd)
  have h₁ : 2^k ≤ n := by
    have hu : X.peak / h ≤ n := (div_le_iff₀ hh).mpr (peak_bound X)
    have hv : (⌊X.peak / h⌋₊ : ℚ) ≤ n := (Nat.floor_le (by linarith)).trans hu
    exact (Nat.log2_self_le (Nat.ne_of_gt hn)).trans (by exact_mod_cast hv)
  have hl : (rows X).length = n := by simp [rows]
  rw [order,peak_eq,hl,min_eq_right]
  exact (order_le k).trans (by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ h₁)

end DSA.Machine.Boxing.Fine
