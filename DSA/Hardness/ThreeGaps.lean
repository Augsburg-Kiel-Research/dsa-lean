/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Swap
public import DSA.Hardness.Spacing
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Counting rooms among narrow gaps

Each short request in an incomplete gap needs at least two tall
requests in the same gap. This charge yields a bound using only the
width covered at the initial checkpoint and the total tall inventory.
-/

namespace DSA.Hardness.Three
open Finset

variable {m b v u D F L e R : ℕ}

/-- A total uncovered width of 22e costs at most 22e/5 rooms. -/
theorem room_bound {A : Finset ℕ} {w s t : ℕ → ℕ}
    (cover : 22*(m-e) ≤ ∑ p ∈ A, w p)
    (tall : (∑ p ∈ A, t p) ≤ 2*m)
    (each : ∀ p ∈ A, 5*s p + 6*t p = w p ∧ w p ≤ 22 ∧
      (w p = 0 ∨ w p = 22 ∨ s p + 1 ≤ t p)) :
    5*(m - (A.filter (fun p => w p = 22)).card) ≤ 22*e := by
  have law (p) (hp : p ∈ A) : 2*s p ≤ t p + 2*(if w p = 22 then 1 else 0) := by
    obtain ⟨eq,hw,gap⟩ := each p hp
    rw [← eq] at hw gap ⊢
    exact Swap.local_charge (s p, t p) hw gap
  have charge := sum_le_sum law
  have count : (∑ p ∈ A, if w p = 22 then 1 else 0) = (A.filter (fun p => w p = 22)).card := by
    rw [card_eq_sum_ones, sum_filter]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, count] at charge
  have total : 5*(∑ p ∈ A, s p) + 6*(∑ p ∈ A, t p) = ∑ p ∈ A, w p := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun p hp => (each p hp).1)
  rw [← total] at cover
  omega

/-- Deleting at most k gaps of width at most 22 adds at most k to e. -/
theorem width_after {A B : Finset ℕ} {w : ℕ → ℕ} {k : ℕ}
    (cover : 22*(m-e) ≤ ∑ p ∈ A, w p)
    (narrow : ∀ p ∈ A, w p ≤ 22) (sub : B ⊆ A) (loss : A.card ≤ B.card + k) :
    22*(m-(e+k)) ≤ ∑ p ∈ B, w p := by
  have h := sum_le_sum (s := A \ B) (fun p hp => narrow p (mem_sdiff.mp hp).1)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub] at h
  have := sum_sdiff sub (f := w)
  omega

/-- The ceiling logarithm of the number of array blocks. -/
theorem bit_bound (hu : 1 ≤ u) (hm : m = 2*u^2) : Nat.clog 2 m ≤ 2*u-1 := by
  have h := Nat.lt_two_pow_self (n := u-1)
  have le : u ≤ 2^(u-1) := by omega
  apply Nat.clog_le_of_le_pow
  rw [hm, show 2*u-1 = (u-1)*2+1 by omega, pow_succ 2, Nat.mul_comm 2 (u^2), pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 2)

/-- The first nine scans remove at most 9D narrow gaps. The remaining
42L+2 scans affect only rooms that already have width 22. -/
theorem array_bound (hu : 1 ≤ u) (hL : L ≤ 2*u)
    (walls : F ≤ 4*u*D+32) (bad : b ≤ 6*F+10*D+32) (runs : v ≤ b+D+1)
    (loss : 5*R ≤ 22*(b+v+9*D) + 5*((42*L+2)*D)) :
    R ≤ 430*u*D+1976 := by
  have du := Nat.le_mul_of_pos_left D hu
  have ld := Nat.mul_le_mul_right D hL
  simp only [Nat.add_mul, Nat.mul_assoc] at walls ld loss ⊢
  omega

/-- Initialization holes may be handled entirely by the first nine scans.
Then the block bound only needs to include vacancies at the final slot. -/
theorem array_bound_sharp (hu : 4 ≤ u) (hL : L ≤ 2*u-1)
    (walls : F ≤ 4*u*D+32) (bad : b ≤ 6*F+D+32) (runs : v ≤ b+D+1)
    (loss : 5*R ≤ 22*(b+v+9*D) + 5*((42*L+2)*D)) :
    R ≤ 299*u*D+1976 := by
  have du := Nat.mul_le_mul_right D hu
  have ld := Nat.mul_le_mul_right D (show L+1 ≤ 2*u by omega)
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at walls ld loss ⊢
  omega

end DSA.Hardness.Three
