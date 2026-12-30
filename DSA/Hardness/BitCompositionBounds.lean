/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Length estimates for the quasipolynomial clock

Polynomial growth of an encoded reduction gives linear growth of its
binary logarithm. A power-exponential bound with that logarithm as
parameter is absorbed in the native quasipolynomial clock.
-/

namespace DSA.Hardness.Bit

theorem log_polynomial {c d n z : ℕ} (h : z ≤ c * (n+1)^d) :
    Nat.log 2 z ≤ (d+c) * Nat.log 2 n + (d+c) := by
  have hn : n + 1 ≤ 2^(Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hz : z ≤ 2^((Nat.log 2 n + 1)*d+c) := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
    exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hn d))
  refine (Nat.log_mono_right hz).trans ?_
  rw [Nat.log_pow Nat.one_lt_two, Nat.mul_comm (_ + 1), Nat.mul_add, Nat.mul_one,
    Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right d c)) _

theorem absorb (C d k n : ℕ) :
    2^(C*(Nat.log 2 n+1)^k) * (n+1)^d ≤
      2^(C+d) * 2^((Nat.log 2 n+1)^(C+d+(k+1))) := by
  let L := Nat.log 2 n + 1
  have hn : n + 1 ≤ 2^L := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn d)).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases h : L = 1
  · change C*L^k + L*d ≤ C+d + L^(C+d+(k+1))
    simp [h]
  have hL : 2 ≤ L := by dsimp [L] at *; omega
  have h₁ : L^k ≤ L^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : L ≤ L^(k+1) := (Nat.pow_one L).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have h₃ : C+d ≤ L^(C+d) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL _)
  change C*L^k + L*d ≤ C+d + L^(C+d+(k+1))
  rw [Nat.mul_comm L d,Nat.pow_add L (C+d)]
  exact (Nat.add_le_add (Nat.mul_le_mul_left C h₁) (Nat.mul_le_mul_left d h₂)).trans
    (by rw [← Nat.add_mul]; exact (Nat.mul_le_mul_right _ h₃).trans (Nat.le_add_left _ _))

end DSA.Hardness.Bit
