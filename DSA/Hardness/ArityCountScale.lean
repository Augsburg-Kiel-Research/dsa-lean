/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
## Parameters of the fixed-round grid

The number of rounds is fixed, while the odd arity and the side
of the grid grow together with the number of input clauses.
-/

namespace DSA.Hardness.Arity

structure Scale (m r t L : ℕ) : Prop where
  low : 7 ≤ r
  odd : r%2 = 1
  rows : m = r^2*(r^t+1)
  bits : L = Nat.clog 2 m

namespace Scale

variable {m r t L : ℕ} (s : Scale m r t L)
include s

theorem hr : 7 ≤ r ∧ r%2 = 1 := ⟨s.low,s.odd⟩

theorem pos : 0 < r := lt_of_lt_of_le (by decide : 0 < 7) s.low

theorem size : 49 ≤ m := by
  rw [s.rows]
  exact (Nat.pow_le_pow_left s.low 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem rows_pos : 0 < m := by have := s.size; omega

theorem width : m ≤ 2^L := by rw [s.bits]; exact Nat.le_pow_clog (by decide) _

theorem bits_ge : 6 ≤ L := by
  have le : 2^5 < 2^L := lt_of_lt_of_le (by decide : 2^5 < 49) (s.size.trans s.width)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp le

theorem bits_pos : 0 < L := by have := s.bits_ge; omega

end Scale
end DSA.Hardness.Arity
