/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallSpacing

@[expose] public section

/-!
# Finite mean-square inequality

The triangular weighting is realized by summing over all ordered
pairs of times in [0,N). Thus no infinite series or common period is
needed in the computation or in this version of the argument.
-/
namespace DSA.Small
open Finset
open scoped ComplexConjugate

noncomputable section

def signal (S : Finset ℚ) (z : ℚ → ℂ) (t : ℚ) := ∑ x ∈ S, z x * wave (x*t)

theorem kernel_square (n : ℕ) (x : ℚ) :
    (↑(‖kernel n x‖^2) : ℂ) = ∑ i ∈ range n, ∑ j ∈ range n, wave (x*(i-j:ℚ)) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,kernel,map_sum,sum_mul]
  simp only [mul_sum,mul_sub,wave_sub]

theorem signal_square (S : Finset ℚ) (z : ℚ → ℂ) (t : ℚ) :
    (↑(‖signal S z t‖^2) : ℂ) = ∑ x ∈ S, ∑ y ∈ S, z x * conj (z y) * wave ((x-y)*t) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,signal,map_sum,sum_mul]
  simp only [mul_sum,sub_mul,wave_sub,map_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem swap_four {α β : Type} {R : Type} [AddCommMonoid R] (A : Finset α) (B : Finset β)
    (f : α → α → β → β → R) :
    ∑ i ∈ A, ∑ j ∈ A, ∑ x ∈ B, ∑ y ∈ B, f i j x y =
      ∑ x ∈ B, ∑ y ∈ B, ∑ i ∈ A, ∑ j ∈ A, f i j x y := by
  simpa only [sum_product] using sum_comm (s := A ×ˢ A) (t := B ×ˢ B)
    (f := fun i j => f i.1 i.2 j.1 j.2)

theorem weighted_square (S : Finset ℚ) (z : ℚ → ℂ) (N : ℕ) :
    (↑(∑ i ∈ range N, ∑ j ∈ range N, ‖signal S z (i-j:ℚ)‖^2) : ℂ) =
    ∑ x ∈ S, ∑ y ∈ S, z x * conj (z y) * (↑(‖kernel N (x-y)‖^2):ℂ) := by
  simp only [Complex.ofReal_sum,signal_square,kernel_square,mul_sum]
  exact swap_four (range N) S (fun i j x y => z x * conj (z y) * wave ((x-y)*(i-j:ℚ)))

theorem weighted_bound {S : Finset ℚ} {N : ℕ} (hs : Spaced S N) (z : ℚ → ℂ) :
    ∑ i ∈ range N, ∑ j ∈ range N, ‖signal S z (i-j:ℚ)‖^2 ≤
      9 * (N:ℝ)^2 * ∑ x ∈ S, ‖z x‖^2 := by
  let f (x y : ℚ) := ‖z x‖^2 * ‖kernel N (y-x)‖^2
  have hh : ∑ x ∈ S, ∑ y ∈ S, f x y ≤ 9 * (N:ℝ)^2 * ∑ x ∈ S, ‖z x‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    dsimp only [f]
    rw [← mul_sum, mul_comm (9*_)]
    exact mul_le_mul_of_nonneg_left (row_bound hs hx) (sq_nonneg _)
  let A := ∑ i ∈ range N, ∑ j ∈ range N, ‖signal S z (i-j:ℚ)‖^2
  have he : A ≤ ‖(A:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  rw [show (A:ℂ) = _ from weighted_square S z N] at he
  refine (he.trans (norm_sum_le _ _)).trans ?_
  have h : ∀ x ∈ S, ‖∑ y ∈ S, z x * conj (z y) * (↑(‖kernel N (x-y)‖^2):ℂ)‖ ≤
      ∑ y ∈ S, (f x y + f y x) / 2 := by
    intro x _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro y _
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    unfold f
    rw [show y-x = -(x-y) by ring,norm_kernel_neg]
    nlinarith [mul_nonneg (sq_nonneg (‖z x‖ - ‖z y‖)) (sq_nonneg ‖kernel N (x-y)‖)]
  apply (sum_le_sum h).trans
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [show ∑ x ∈ S, ∑ y ∈ S, f y x = ∑ x ∈ S, ∑ y ∈ S, f x y from sum_comm]
  linarith

end
end DSA.Small
