/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallKernel

@[expose] public section

/-!
# Row sums for separated frequencies
-/
namespace DSA.Small
open Finset
noncomputable section

def Spaced (S : Finset ℚ) (N : ℕ) := ∀ x ∈ S, ∀ y ∈ S, x < y →
  1 ≤ (N:ℚ)*(y-x) ∧ 1 ≤ (N:ℚ)*(1-(y-x))

variable {S : Finset ℚ} {N : ℕ}

theorem envelope_sum {f : ℚ → ℚ} (h : ∀ x ∈ S, ∀ y ∈ S, x < y →
    1 ≤ (N:ℚ)*(f y - f x) ∨ 1 ≤ (N:ℚ)*(f x - f y)) :
    ∑ y ∈ S, envelope N (f y) ≤ (N:ℝ)^2*2 := by
  let k := fun y => ⌊(N:ℚ)*f y⌋₊
  let T := S.filter fun y => 0 < k y
  have inj : Set.InjOn k ↑T := by
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have h₁ : (k x:ℚ) ≤ (N:ℚ) * f x := Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hx'))
    have h₂ : (k x:ℚ) ≤ (N:ℚ) * f y := by
      rw [he]; exact Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hy'))
    have h₃ : (N:ℚ) * f x < (k x:ℚ)+1 := Nat.lt_floor_add_one _
    have h₄ : (N:ℚ) * f y < (k x:ℚ)+1 := by rw [he]; exact Nat.lt_floor_add_one _
    rcases lt_trichotomy x y with hlt | hxy | hgt
    · rcases h x hx y hy hlt with ht | ht <;> linarith
    · exact hxy
    · rcases h y hy x hx hgt with ht | ht <;> linarith
  have he : ∑ y ∈ S, envelope N (f y) = (N:ℝ)^2 * ∑ i ∈ T.image k, fraction i := by
    rw [sum_image inj,mul_sum]
    rw [← sum_filter_of_ne (p := fun y => 0 < k y) (s := S) (f := fun y => envelope N (f y))
      (by intro x _ he; simp [envelope] at he; exact Nat.floor_pos.mpr he.2)]
    apply sum_congr rfl
    intro x _
    simp [envelope,fraction,k,div_eq_mul_inv]
  rw [he]
  exact mul_le_mul_of_nonneg_left (fraction_set _) (sq_nonneg _)

theorem one_side {x : ℚ} (h : 1 ≤ (N:ℚ)*x) (h' : 1 ≤ (N:ℚ)*(1-x)) :
    ‖kernel N x‖^2 ≤ envelope N x + envelope N (1-x) := by
  by_cases hx : x ≤ 1/2
  · exact (kernel_cost h hx).trans (le_add_of_nonneg_right (envelope_nonneg _ _))
  have he : ‖kernel N (1-x)‖ = ‖kernel N x‖ := by
    rw [show 1-x = -x+1 by ring,kernel_shift,norm_kernel_neg]
  rw [← he]
  exact (kernel_cost h' (by linarith)).trans (le_add_of_nonneg_left (envelope_nonneg _ _))

theorem row_bound (hs : Spaced S N) {x : ℚ} (hx : x ∈ S) :
    ∑ y ∈ S, ‖kernel N (y-x)‖^2 ≤ 9 * (N:ℝ)^2 := by
  have hm (r : ℚ) : ∑ y ∈ S, envelope N (r-y) ≤ (N:ℝ)^2*2 := by
    apply envelope_sum
    intro a ha b hb hab
    right
    rw [show r-a-(r-b)=b-a by ring]
    exact (hs a ha b hb hab).1
  have hp (r : ℚ) : ∑ y ∈ S, envelope N (r+y) ≤ (N:ℝ)^2*2 := by
    apply envelope_sum
    intro a ha b hb hab
    left
    rw [show r+b-(r+a)=b-a by ring]
    exact (hs a ha b hb hab).1
  let F y := (if x=y then (N:ℝ)^2 else 0) +
    (envelope N (-x+y) + envelope N (1+x-y)) +
    (envelope N (x-y) + envelope N (1-x+y))
  have h (y : ℚ) (hy : y ∈ S) : ‖kernel N (y-x)‖^2 ≤ F y := by
    unfold F
    have h₁ := add_nonneg (envelope_nonneg N (-x+y)) (envelope_nonneg N (1+x-y))
    have h₂ := add_nonneg (envelope_nonneg N (x-y)) (envelope_nonneg N (1-x+y))
    rcases lt_trichotomy x y with hlt | he | hgt
    · have ha := one_side (hs x hx y hy hlt).1 (hs x hx y hy hlt).2
      rw [show 1-(y-x) = 1+x-y by ring, show y-x = -x+y by ring] at ha
      rw [ite_eq_right hlt.ne,zero_add,show y-x = -x+y by ring]
      exact ha.trans (le_add_of_nonneg_right h₂)
    · rw [ite_eq_left he]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_kernel_le _ _) 2).trans
        ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))
    · have ha := one_side (hs y hy x hx hgt).1 (hs y hy x hx hgt).2
      rw [show 1-(x-y) = 1-x+y by ring] at ha
      rw [ite_eq_right hgt.ne',zero_add,show y-x = -(x-y) by ring,norm_kernel_neg]
      exact ha.trans (le_add_of_nonneg_left h₁)
  apply (sum_le_sum h).trans
  unfold F
  simp only [sum_add_distrib,sum_ite_eq,ite_eq_left hx]
  linarith [hp (-x),hm (1+x),hm x,hp (1-x)]

end
end DSA.Small
