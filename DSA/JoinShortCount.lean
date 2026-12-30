/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinShortOrders

@[expose] public section

/-!
# Quantitative bound from counting the two orders

A necessary condition for all orders to fit in height n+D is
n ≤ 2³³ D³ once D is at least the binary logarithm of n and s
is the binary logarithm rounded up. The argument uses integer
powers, avoiding Stirling's formula and fractional exponents.
-/

namespace DSA.Join.Short

theorem factorial_lower (n : ℕ) : n^n ≤ 4^n * n.factorial := by
  apply (Nat.mul_le_mul_right_iff (Nat.factorial_pos n)).mp
  calc
    _ ≤ (n+n).factorial := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)).trans
        Nat.factorial_mul_pow_le_factorial
    _ = n.centralBinom * n.factorial * n.factorial := by
      rw [Nat.centralBinom,two_mul]
      exact (Nat.add_choose_mul_factorial_mul_factorial n n).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow n))

variable {s n D U A : ℕ}

theorem first_estimate (hu : 1 ≤ U) (hn : n ≤ A*U) (h₂ : D+2 ≤ A) (ha : D+s ≤ A)
    (hs : 0 < s) (hd : D ≤ n) (hu' : U ≤ 2^s)
    (hp : ∀ σ : Equiv.Perm (Fin n), opt (joined σ hs) ≤ ((n+D:ℕ) : ℝ)) :
    n^n ≤ (2^14 * A^2)^n * U^((n+D)/2) := by
  have hh : n+D ≤ 2*n := by omega
  have hb : U ^ ((n+D)/s) ≤ 4^n := calc
    _ ≤ (2^s)^((n+D)/s) := Nat.pow_le_pow_left hu' _
    _ ≤ 2^(2*n) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.mul_div_le (n+D) s).trans hh)
    _ = _ := by rw [pow_mul]; rfl
  have hc : 4^(n+D) ≤ (4^2)^n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh
  apply (factorial_lower n).trans
  apply (Nat.mul_le_mul_left _ (count_orders hs hu hn h₂ ha hp)).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hc)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hb)))).trans
  apply le_of_eq
  rw [show (2:ℕ)^14 = 4 * (4^2) * (4^2) * 4 * 2^2 by decide]
  simp only [mul_pow,← pow_mul]
  ring

theorem second_estimate (h₀ : 0 < n) (hu : 1 ≤ U) (hlo : n ≤ A*U) (hhi : A*U ≤ 2*n)
    (h₂ : D+2 ≤ A) (ha : D+s ≤ A) (hs : 0 < s) (hd : D ≤ n) (hu' : U ≤ 2^s)
    (hd' : s*D ≤ n) (hp : ∀ σ : Equiv.Perm (Fin n), opt (joined σ hs) ≤ ((n+D:ℕ) : ℝ)) :
    n ≤ 2^30 * A^3 := by
  have h₁ := first_estimate hu hlo h₂ ha hs hd hu' hp
  have h₂' : U^D ≤ 2^n := by
    apply (Nat.pow_le_pow_left hu' D).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hd'
  have he : (n^2)^n ≤ (2^29 * A^4 * U)^n := calc
    _ = (n^n)^2 := by rw [← pow_mul,mul_comm,pow_mul]
    _ ≤ ((2^14 * A^2)^n * U^((n+D)/2))^2 := Nat.pow_le_pow_left h₁ _
    _ ≤ ((2^14 * A^2)^n)^2 * U^(n+D) := by
      rw [mul_pow,← pow_mul U]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (by omega))
    _ ≤ ((2^14 * A^2)^n)^2 * (U^n * 2^n) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂')
    _ = _ := by
      rw [← pow_mul,mul_comm n 2,pow_mul,← mul_pow,← mul_pow]
      congr 1
      ring
  have hf := (Nat.pow_le_pow_iff_left h₀.ne').mp he
  apply (Nat.mul_le_mul_right_iff h₀).mp
  rw [← pow_two]
  exact hf.trans (calc
    _ = 2^29 * A^3 * (A*U) := by ring
    _ ≤ 2^29 * A^3 * (2*n) := Nat.mul_le_mul_left _ hhi
    _ = _ := by ring)

end DSA.Join.Short
