/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMInput

@[expose] public section

/-!
# A compositional bound for the cost of the height stream

A linear allowance pays for arguments and results. Its squared
logarithmic factor is applied just once after all iterations.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

abbrev fee := Round.chargeBound

theorem log_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (Nat.le_log2 (by omega : b ≠ 0)).mpr ((Nat.log2_self_le ha).trans h)

theorem fee_mono {a b : ℕ} (h : a ≤ b) : fee a ≤ fee b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.pow_le_pow_left
    (Nat.succ_le_succ (log_mono (Nat.mul_le_mul_left _ h))) _)

theorem fee_add (a b : ℕ) : fee a + fee b ≤ fee (a+b) := by
  let L (n : ℕ) := ((3*n).log2+1)^2
  have hm {a b : ℕ} (h : a ≤ b) : L a ≤ L b :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (log_mono (Nat.mul_le_mul_left _ h))) _
  have h₁ := Nat.mul_le_mul_left (100*a) (hm (Nat.le_add_right a b))
  have h₂ := Nat.mul_le_mul_left (100*b) (hm (Nat.le_add_left b a))
  change 100*a*L a + 100*b*L b ≤ 100*(a+b)*L (a+b)
  rw [mul_add,add_mul]
  exact Nat.add_le_add h₁ h₂

theorem fee_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range n, fee (f i) ≤ fee (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simp [fee,Round.chargeBound]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans (fee_add _ _)

theorem linear (n : ℕ) : 100*n ≤ fee n :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem fee_le (n : ℕ) : n ≤ fee n := (by omega : n ≤ 100*n).trans (linear n)

theorem width_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b := by
  rw [Round.width_nat,Round.width_nat]
  exact Nat.succ_le_succ (Nat.size_le_size h)

theorem width_prod (a b : ℕ) : bits (a*b:ℕ) ≤ bits a + bits b := by
  rw [Nat.cast_mul]
  exact product _ _

theorem mult_price {a b : ℕ} {u : ℕ} (h : bits a + bits b ≤ u) :
    price .mul a b ≤ fee u := by
  let m := bits a + bits b + bits ((a:ℤ)*b)
  have he : m ≤ 2*u := by
    unfold m
    have := product (a:ℤ) b
    omega
  change m*((m.log2+1)^2) ≤ 100*u*((3*u).log2+1)^2
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
    (Nat.succ_le_succ (log_mono (by omega))) _)

def N (X : Instance (Fin n)) (ε : ℚ) := inputLength (input X ε)
def W (X : Instance (Fin n)) (ε : ℚ) := bits (32*N X ε*(d ε+1):ℕ) + 10

theorem room (X : Instance (Fin n)) (ε : ℚ) : 2*n+2 ≤ N X ε :=
  (count X ε).symm.le.trans (words_le _)

theorem capacity (X : Instance (Fin n)) (ε : ℚ) : 10 ≤ W X ε := by unfold W;omega

theorem padded (X : Instance (Fin n)) (ε : ℚ) : N X ε ≤ 32*N X ε*(d ε+1) :=
  (by omega : N X ε ≤ 32*N X ε).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem fits {i : ℕ} (h : i ≤ 32*N X ε*(d ε+1)) : bits i ≤ W X ε :=
  (width_mono h).trans (Nat.le_add_right _ _)

theorem fits' {i : ℕ} (h : i ≤ 2*n+2) : bits i ≤ W X ε :=
  fits (h.trans ((room X ε).trans (padded X ε)))

theorem precision_eq (hn : 0 < n) (he : 0 < ε) :
    (8*n*d ε).size = Near.precision n (d ε) :=
  Round.size_log (Nat.mul_pos (Nat.mul_pos (by decide) hn) (dp he))

theorem width (X : Instance (Fin n)) (ε : ℚ) :
    Round.width X (d ε) ≤ W X ε := by
  have hn := room X ε
  have hv : Round.volume X ≤ N X ε := by unfold N; rw [pair_sum]; omega
  have hp : Near.precision n (d ε) ≤ 8*n*d ε + 1 := Nat.succ_le_succ (Nat.log2_le_self _)
  have hm := Nat.mul_le_mul_right (d ε) hn
  have hh : Round.volume X + 32*n*d ε + Near.precision n (d ε) ≤ 32*N X ε*(d ε+1) := by
    rw [Nat.mul_add _ (d ε),Nat.mul_one]
    linarith
  rw [Round.width,← Round.width_nat]
  exact fits hh

theorem word_bound (he : 0 < ε) (X : Instance (Fin n)) :
    W X ε ≤ (N X ε).size + (d ε).size + 22 := by
  have hd := dp he
  have h := (width_mono (show d ε+1 ≤ 2*d ε by omega)).trans (width_prod _ _)
  have h₁ := width_prod 32 (N X ε)
  have h₂ := width_prod (32*N X ε) (d ε+1)
  unfold W
  rw [show bits (32:ℕ) = 7 by rfl] at h₁
  rw [show bits (2:ℕ) = 3 by rfl] at h
  rw [Round.width_nat (d ε)] at h
  rw [Round.width_nat (N X ε)] at h₁
  omega

end DSA.RAM.Height
