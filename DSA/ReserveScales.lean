/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Parameters
public import DSA.ReserveEnds

/-!
# Widths of cells, bands and selected gaps

The natural-number grid counts are those of the finite search.
Candidate i, starting at zero, uses the grid of width w (i+1). Its
parent has width w i and its two neighbors have width w (i+2).
-/

@[expose] public section

namespace DSA.Reserve.Scales

open DSA.Parameters

variable {S D : ℕ}

def w (S j : ℕ) : ℚ := 1 / (count S j : ℚ)

def β (S : ℕ) : ℚ := 1 / (S : ℚ)^15

def band (S j : ℕ) : ℚ := 2*S*w S j

def lower (S i : ℕ) : ℚ := β S * w S (i+1) / 4

def upper (S i : ℕ) : ℚ := (S : ℚ)^6 * band S (i+1)

theorem w_pos (hs : 0 < S) (i : ℕ) : 0 < w S i :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (count_pos hs i))

theorem succ (S i : ℕ) : w S (i+1) = w S i / (2*(S : ℚ)^49) := by
  have he : count S (i+1) = count S i * (2*S^49) := by
    unfold count
    rw [pow_succ _ i,← mul_assoc]
  simp only [w, he, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, div_div]

theorem w_anti (hs : 0 < S) : Antitone (w S) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [succ]
  have h : (1 : ℚ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  apply div_le_self (w_pos hs i).le
  linarith [one_le_pow₀ (n := 49) h]

theorem lower_pos (hs : 0 < S) (i : ℕ) : 0 < lower S i := by
  have hw := w_pos hs (i+1)
  unfold lower β
  positivity

theorem upper_pos (hs : 0 < S) (i : ℕ) : 0 < upper S i := by
  have hw := w_pos hs (i+1)
  unfold upper band
  positivity

theorem upper_eq (hs : 0 < S) (i : ℕ) : upper S i = w S i / (S : ℚ)^42 := by
  rw [upper, band, succ]
  field_simp

theorem upper_next (hs : 0 < S) (i : ℕ) :
    upper S i = 4*(S : ℚ)^56 * w S (i+2) := by
  rw [upper, band, succ S (i+1)]
  field_simp
  ring

theorem fringe_ratio (hs : 0 < S) (i : ℕ) :
    2*w S (i+1) / upper S i = 1/(S : ℚ)^7 := by
  have hw := w_pos hs (i+1)
  rw [upper,band]
  field_simp

theorem imposed_ratio (hs : 0 < S) (i : ℕ) :
    12*band S (i+1) / upper S i = 12/(S : ℚ)^6 := by
  have hw := w_pos hs (i+1)
  rw [upper,band]
  field_simp

theorem overhang_ratio (hs : 0 < S) (i : ℕ) :
    2*w S (i+2) = 4/(S : ℚ)^34 * lower S i := by
  rw [lower,β,succ S (i+1)]
  field_simp

theorem overhang (hs : 8 ≤ S) (i : ℕ) :
    2*w S (i+2) ≤ (1/(S : ℚ))^4 * lower S i := by
  have h : (8 : ℚ) ≤ S := by exact_mod_cast hs
  have hp : 0 < S := by omega
  rw [overhang_ratio hp, div_pow, one_pow]
  apply mul_le_mul_of_nonneg_right _ (lower_pos hp i).le
  apply inverse_compare (by positivity) 30 4
  exact le_trans (by linarith : 4 ≤ (S : ℚ)) (le_self_pow₀ (by linarith) (by decide))

theorem gap_limit (hs : 8 ≤ S) (i : ℕ) :
    upper S i + 2*w S (i+2) ≤ β S * w S i := by
  have h : (8 : ℚ) ≤ S := by exact_mod_cast hs
  have hp : 0 < S := by omega
  have h₁ : (1 : ℚ) ≤ S := by linarith
  have hw := w_pos hp (i+1)
  have he : 2*w S (i+2) ≤ upper S i := by
    rw [upper,band]
    have hn : (1 : ℚ) ≤ (S : ℚ)^6 := one_le_pow₀ h₁
    apply (mul_le_mul_of_nonneg_left (w_anti hp (Nat.le_succ (i+1))) (by norm_num : (0:ℚ) ≤ 2)).trans
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hn)
    nlinarith
  apply (add_le_add le_rfl he).trans
  rw [← two_mul, upper_eq hp, β, show 2 * (w S i / (S : ℚ)^42) =
    2/(S : ℚ)^42 * w S i by ring]
  apply mul_le_mul_of_nonneg_right _ (w_pos hp i).le
  apply inverse_compare (by positivity) 27 15
  exact le_trans (by linarith : 2 ≤ (S : ℚ)) (le_self_pow₀ h₁ (by decide))

theorem separate (hs : 8 ≤ S) (i : ℕ) : upper S (i+1) < lower S i := by
  have h : (8 : ℚ) ≤ S := by exact_mod_cast hs
  have hp : 0 < S := by omega
  have ha : (4 : ℚ) < (S : ℚ)^27 :=
    lt_of_lt_of_le (by linarith : 4 < (S : ℚ)) (le_self_pow₀ (by linarith) (by decide))
  have hw := w_pos hp (i+1)
  rw [upper_eq hp, lower, β]
  field_simp
  linarith

theorem bands (hs : 8 ≤ S) {i j : ℕ} (h : i < j) : band S j ≤ β S * w S i := by
  have hp : 0 < S := by omega
  have ha : (1 : ℚ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have hw := w_pos hp (i+1)
  have hb : band S j ≤ band S (i+1) :=
    mul_le_mul_of_nonneg_left (w_anti hp h) (by positivity)
  have hu : band S (i+1) ≤ upper S i :=
    le_mul_of_one_le_left (by unfold band; positivity) (one_le_pow₀ ha)
  exact (hb.trans hu).trans ((le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (w_pos hp (i+2)).le)).trans (gap_limit hs i))

theorem room (hd : 1024 ≤ D) : 9 * stages D * D ≤ base D := by
  have hs : 1 ≤ stages D := Nat.pow_pos (by omega)
  have hm : D ≤ stages D := Nat.le_self_pow (by decide) D
  calc
    _ ≤ 9 * stages D * stages D := Nat.mul_le_mul_left _ hm
    _ = 9 * (stages D)^2 := by ring
    _ ≤ base D := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hs (by decide))

end DSA.Reserve.Scales
