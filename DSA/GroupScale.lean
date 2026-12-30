/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRoot
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {p q z z' b i j B s : ℕ} {u v w : ℚ} {ι : Type} {X : Instance ι}


/-- A denominator for all arithmetic on a normalized integer instance.
Here p is the integer peak, and q is the reciprocal of τ. -/
def scale (p q : ℕ) := 4*p*q^18

def Code (s : ℕ) (u : ℚ) (z : ℕ) := (s:ℚ)*u = z

theorem Code.zero (s : ℕ) : Code s 0 0 := by simp [Code]

theorem Code.add (h : Code s u z) (h' : Code s v z') : Code s (u+v) (z+z') := by
  unfold Code at *
  rw [mul_add,h,h',Nat.cast_add]

theorem Code.sub (h : Code s u z) (h' : Code s v z')
    (hv : v ≤ u) : Code s (u-v) (z-z') := by
  unfold Code at *
  have he : z' ≤ z := (Nat.cast_le (α := ℚ)).mp
    (by rw [← h,← h']; exact mul_le_mul_of_nonneg_left hv (by positivity))
  rw [mul_sub,h,h',Nat.cast_sub he]

theorem Code.le (h : Code s u z) (h' : Code s v z') (hs : 0 < s) :
    z ≤ z' ↔ u ≤ v := by
  unfold Code at *
  rw [← Nat.cast_le (α := ℚ),← h,← h',mul_le_mul_iff_right₀ (by positivity : 0 < (s:ℚ))]

theorem Code.lt (h : Code s u z) (h' : Code s v z') (hs : 0 < s) :
    z < z' ↔ u < v := lt_iff_lt_of_le_iff_le (h'.le h hs)

theorem Code.min (h : Code s u z) (h' : Code s v z') (hs : 0 < s) :
    Code s (min u v) (min z z') := by
  rcases le_total u v with e|e
  · rw [min_eq_left e,min_eq_left ((h.le h' hs).mpr e)]
    exact h
  · rw [min_eq_right e,min_eq_right ((h'.le h hs).mpr e)]
    exact h'

theorem Code.div (h : Code s u z) (h' : Code s v z') (hs : 0 < s) :
    z/z' = ⌊u/v⌋₊ := by
  have he : (z:ℚ)/z' = u/v := by
    unfold Code at *
    rw [← h,← h',mul_div_mul_left _ _ (by positivity : (s:ℚ) ≠ 0)]
  rw [← he,Nat.floor_div_natCast,Nat.floor_natCast]

theorem Code.unique (h : Code s u z) (h' : Code s u z') : z = z' := by
  unfold Code at *
  exact Nat.cast_injective (h.symm.trans h')

theorem scale_pos (hp : 0 < p) (hq : 0 < q) : 0 < scale p q := by
  unfold scale
  positivity

theorem height_code (hp : 0 < p) (q i : ℕ) :
    Code (scale p q) ((i:ℚ)/p) (4*q^18*i) := by
  unfold Code scale
  push_cast
  field_simp

theorem power_code (p : ℕ) (hq : 0 < q) (hi : i ≤ 18) :
    Code (scale p q) ((1/(q:ℚ))^i) (4*p*q^(18-i)) := by
  unfold Code scale
  push_cast
  rw [div_pow,one_pow,mul_one_div,div_eq_iff (by positivity),mul_assoc (4*(p:ℚ)),
    ← pow_add,Nat.sub_add_cancel hi]

theorem threshold_code (p : ℕ) (hq : 0 < q) :
    Code (scale p q) (3*(1/(q:ℚ))/4) (3*p*q^17) := by
  unfold Code scale
  push_cast
  field_simp

theorem row_code (p : ℕ) (hq : 0 < q) :
    Code (scale p q) ((1/(q:ℚ))^18) (4*p) := by
  simpa using power_code p hq (le_refl 18)

end DSA.RAM.Grouping
