/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TrialCount

@[expose] public section

/-!
# Sizes of the shared grids

The grid index j in this file starts at zero, so count S j is the
reciprocal of w_{j+1}. We keep the size calculations in the natural
numbers, including the reciprocals of τ, B and the tiny threshold.
-/
namespace DSA.Parameters
open Finset Rounding Machine

def stages (D : ℕ) := D^6
def base (D : ℕ) := 10^6 * (stages D)^6
def rows (S : ℕ) := S^400
def count (S j : ℕ) := rows S * (2*S^6) * (2*S^49)^j
def destinations (D S : ℕ) := 1 + ∑ j ∈ range (D+2), count S j
def precision (D S : ℕ) := 10^5 * S^2 * count S (D+1) * destinations D S
def boxDen (D S : ℕ) := (precision D S)^18
def tinyDen (D S : ℕ) := (precision D S)^40
def bits (D : ℕ) := 160000*D*(D.log2+1)
def classes (D : ℕ) := D * bits D

variable {D S d : ℕ}

theorem base_large (hd : 1024 ≤ D) : D + 3 ≤ base D := by
  have hh : D ≤ (stages D)^6 := (Nat.le_self_pow (by decide : 6 ≠ 0) D).trans
    (Nat.le_self_pow (by decide : 6 ≠ 0) _)
  unfold base
  omega

theorem base_le (hd : 1024 ≤ D) : base D ≤ D^38 := by
  have h : 10^6 ≤ D^2 := le_trans (by decide : 10^6 ≤ 1024^2) (Nat.pow_le_pow_left hd _)
  unfold base stages
  rw [← pow_mul]
  exact (Nat.mul_le_mul_right _ h).trans (by rw [← pow_add])

theorem count_pos (hs : 0 < S) (j : ℕ) : 0 < count S j := by
  unfold count rows
  positivity

theorem destinations_pos (D S : ℕ) : 0 < destinations D S := by
  unfold destinations
  omega

theorem precision_pos (D : ℕ) (hs : 0 < S) : 0 < precision D S :=
  Nat.mul_pos (Nat.mul_pos (by positivity) (count_pos hs _)) (destinations_pos _ _)

theorem count_le (hd : 1024 ≤ D) (hs : D+3 ≤ S) {j : ℕ} (hj : j ≤ D+1) :
    count S j ≤ S^(51*D) := by
  have h : 2 ≤ S := by omega
  calc
    count S j ≤ S^400 * (S*S^6) * (S*S^49)^j :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _)
    _ = S^(407+50*j) := by
      rw [← pow_succ', ← pow_succ', ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem destinations_le (hd : 1024 ≤ D) (hs : D+3 ≤ S) :
    destinations D S ≤ S^(52*D) := by
  have hp : 0 < S := by omega
  calc
    destinations D S ≤ S^(51*D) + ∑ _j ∈ range (D+2), S^(51*D) :=
      Nat.add_le_add (Nat.pow_pos hp) (sum_le_sum fun _ hj =>
        count_le hd hs (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = (D+3)*S^(51*D) := by rw [sum_const,card_range,smul_eq_mul]; ring
    _ ≤ S * S^(51*D) := Nat.mul_le_mul_right _ hs
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right hp (by omega)

theorem precision_le (hd : 1024 ≤ D) (hs : D+3 ≤ S) :
    precision D S ≤ S^(104*D) := by
  have hp : 10^5 ≤ S^2 :=
    le_trans (by decide : 10^5 ≤ 1024^2) (Nat.pow_le_pow_left (by omega) _)
  calc
    precision D S ≤ S^2 * S^2 * S^(51*D) * S^(52*D) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp)
        (count_le hd hs le_rfl)) (destinations_le hd hs)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem tiny_le (hd : 1024 ≤ D) : tinyDen D (base D) ≤ 2 ^ bits D := by
  calc
    tinyDen D (base D) ≤ ((D^38)^(104*D))^40 := Nat.pow_le_pow_left
      ((precision_le hd (base_large hd)).trans (Nat.pow_le_pow_left (base_le hd) _)) _
    _ = D^(158080*D) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ (2^(D.log2+1))^(158080*D) := Nat.pow_le_pow_left Nat.lt_log2_self.le _
    _ ≤ _ := by
      rw [← pow_mul,mul_comm (D.log2+1)]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem classes_le (hd : 1024 ≤ D) : classes D + 2 ≤ D^5 := by
  have hh : D.log2+1 ≤ D := (Nat.log2_lt (by omega : D ≠ 0)).mpr Nat.lt_two_pow_self
  have h : 160002 ≤ D^2 :=
    le_trans (by decide : 160002 ≤ 1024^2) (Nat.pow_le_pow_left hd _)
  have hp : 0 < D^3 := Nat.pow_pos (by omega)
  calc
    classes D + 2 ≤ D*(160000*D*D)+2 := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)) _
    _ ≤ 160002*D^3 := by nlinarith
    _ ≤ D^2*D^3 := Nat.mul_le_mul_right _ h
    _ = D^5 := by rw [← pow_add]

theorem bits_le (hd : 0 < d) : bits (1024*d) ≤ span 1802240000 d := by
  have h : (1024*d).log2 < 10+(d.log2+1) := by
    rw [Nat.log2_lt (by omega : 1024*d ≠ 0), pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
  calc
    bits (1024*d) ≤ 160000*(1024*(d+1))*(11*(d.log2+1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = span 1802240000 d := by unfold span; ring

/-- All the reciprocals fit the same single exponential. -/
theorem tiny_single (hd : 0 < d) :
    tinyDen (1024*d) (base (1024*d)) ≤ single 1802240000 d :=
  (tiny_le (by omega)).trans
    ((Nat.pow_le_pow_right (by decide) (bits_le hd)).trans (span_bound hd _))

end DSA.Parameters
