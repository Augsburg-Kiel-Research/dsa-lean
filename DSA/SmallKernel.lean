/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallWave

@[expose] public section

/-!
# A finite estimate for the triangular Fourier kernel

We work with unnormalized weights and round distances down to a grid.
The reciprocal squares cost at most two on each side of a fixed frequency.
-/
namespace DSA.Small
open Finset Complex
open scoped ComplexConjugate

noncomputable section

theorem norm_wave_sub (x : ℚ) :
    ‖wave x - 1‖ = 2 * |Real.sin (Real.pi * (x : ℝ))| := by
  let a : ℝ := Real.pi * (x : ℝ)
  have he : Complex.exp (-(a:ℂ)*I) * Complex.exp (a*I) = 1 := by
    rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  have hw : Complex.exp (a*I) * Complex.exp (a*I) = wave x := by
    rw [← Complex.exp_add,wave]
    congr 1
    unfold a
    push_cast
    ring
  have hh := congrArg (fun z : ℂ => ‖z * Complex.exp (a*I)‖) (Complex.two_sin a)
  change _ = 2 * |Real.sin a|
  rw [← Complex.ofReal_sin,mul_right_comm _ I,sub_mul,he,hw,norm_mul,
    norm_exp_ofReal_mul_I,mul_one,norm_mul,norm_mul,Complex.norm_I,mul_one,norm_sub_rev,
    Complex.norm_real,Real.norm_eq_abs] at hh
  simpa using hh.symm

theorem kernel_decay {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 1/2) (n : ℕ) :
    ‖kernel n x‖ * (x:ℝ) ≤ 1 := by
  have hx : 0 ≤ (x:ℝ) := by exact_mod_cast h
  have h2 : (x:ℝ) ≤ 1/2 := by simpa using Rat.cast_le (K := ℝ) |>.mpr h'
  have ha := Real.mul_le_sin (show 0 ≤ Real.pi * (x:ℝ) by positivity)
    (by rw [div_eq_mul_one_div]; gcongr)
  have hp := Real.pi_pos
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at ha
  have he := (congrArg norm (kernel_mul n x)).le.trans (norm_sub_le _ _)
  rw [norm_mul,norm_wave_sub,norm_wave,norm_one] at he
  have hh := mul_le_mul_of_nonneg_left (ha.trans (le_abs_self _)) (norm_nonneg (kernel n x))
  nlinarith [mul_nonneg (norm_nonneg (kernel n x)) hx]

def envelope (N : ℕ) (x : ℚ) : ℝ := (N:ℝ)^2 / (⌊(N:ℚ)*x⌋₊:ℝ)^2

theorem envelope_nonneg (N : ℕ) (x : ℚ) : 0 ≤ envelope N x := by unfold envelope; positivity

theorem kernel_cost {N : ℕ} {x : ℚ} (h : 1 ≤ (N:ℚ)*x) (hx : x ≤ 1/2) :
    ‖kernel N x‖^2 ≤ envelope N x := by
  have hn : 0 ≤ x := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) N) h'.le
    linarith
  have hp : (0 : ℝ) < ⌊(N:ℚ)*x⌋₊ := by
    exact_mod_cast (show 0 < ⌊(N:ℚ)*x⌋₊ from Nat.le_floor (by simpa using h))
  have hs : (⌊(N:ℚ)*x⌋₊:ℝ) ≤ (N:ℝ)*x := by
    exact_mod_cast Nat.floor_le (show 0 ≤ (N:ℚ)*x by positivity)
  have hk : ‖kernel N x‖ * (⌊(N:ℚ)*x⌋₊:ℝ) ≤ N := by
    refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (kernel_decay hn hx _)
  rw [envelope,le_div_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hk _

def fraction (i : ℕ) : ℝ := 1/(i:ℝ)^2

theorem fraction_sum (n : ℕ) : ∑ i ∈ range n, fraction i ≤ 2 := by
  have aux (m : ℕ) : ∑ i ∈ range (m+1), fraction i ≤ 2 - 2/((m:ℝ)+1) := by
    induction m with
    | zero => norm_num [fraction]
    | succ m ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [fraction,Nat.cast_succ]
      field_simp
      linarith
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
    (fun i _ _ => show 0 ≤ fraction i by unfold fraction; positivity)).trans
    ((aux n).trans (sub_le_self _ (by positivity)))

theorem fraction_set (s : Finset ℕ) : ∑ i ∈ s, fraction i ≤ 2 := by
  have h : s ⊆ range (s.sum id + 1) := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi))
  exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => show 0 ≤ fraction i by unfold fraction; positivity)).trans
    (fraction_sum _)

end
end DSA.Small
