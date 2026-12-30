/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Additive characters with rational frequencies

All uses of complex numbers in the denominator construction are confined
to the proof. The search for suitable products uses integer comparisons.
-/
namespace DSA.Small
open Finset Complex
open scoped ComplexConjugate

noncomputable section

def wave (x : ℚ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

theorem norm_wave (x : ℚ) : ‖wave x‖ = 1 := by
  unfold wave
  convert Complex.norm_exp_ofReal_mul_I ((x : ℝ) * (2 * Real.pi)) using 3
  push_cast
  ring

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (x y : ℚ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_neg (x : ℚ) : wave (-x) = conj (wave x) := by
  have he : wave (-x) * wave x = 1 := by rw [← wave_add,neg_add_cancel,wave_zero]
  have hc : conj (wave x) * wave x = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_wave]; norm_num
  exact mul_right_cancel₀ (show wave x ≠ 0 from fun e => by simp [e] at he) (he.trans hc.symm)

theorem wave_sub (x y : ℚ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

theorem wave_mul (x : ℚ) (n : ℕ) : wave (x*n) = wave x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,wave_add,ih,pow_succ]

theorem wave_one_iff (x : ℚ) : wave x = 1 ↔ ∃ z : ℤ, x = z := by
  rw [wave,Complex.exp_eq_one_iff]
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,by exact_mod_cast mul_right_cancel₀ hn h⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,by simp⟩

theorem wave_int (z : ℤ) : wave z = 1 := (wave_one_iff _).mpr ⟨z,rfl⟩

theorem wave_shift (x : ℚ) : wave (x+1) = wave x := by
  rw [wave_add,(wave_one_iff 1).mpr ⟨1,by simp⟩,mul_one]

def kernel (n : ℕ) (x : ℚ) := ∑ i ∈ range n, wave (x*i)

theorem kernel_mul (n : ℕ) (x : ℚ) : kernel n x * (wave x - 1) = wave (x*n) - 1 := by
  simp only [kernel,wave_mul,geom_sum_mul]

theorem kernel_int (n : ℕ) (z : ℤ) : kernel n z = n := by
  simp [kernel,wave_mul,wave_int]

theorem kernel_shift (n : ℕ) (x : ℚ) : kernel n (x+1) = kernel n x := by
  simp only [kernel,wave_mul,wave_shift]

theorem kernel_neg (n : ℕ) (x : ℚ) : kernel n (-x) = conj (kernel n x) := by
  simp [kernel,neg_mul,wave_neg]

theorem norm_kernel_neg (n : ℕ) (x : ℚ) : ‖kernel n (-x)‖ = ‖kernel n x‖ := by
  rw [kernel_neg,Complex.norm_conj]

theorem norm_kernel_le (n : ℕ) (x : ℚ) : ‖kernel n x‖ ≤ n := by
  apply (norm_sum_le _ _).trans
  simp [norm_wave]

theorem orthogonal {b : ℕ} (hb : 0 < b) (t : ℤ) :
    kernel b ((t:ℚ)/b) = if (b:ℤ) ∣ t then (b:ℂ) else 0 := by
  have hp : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  split
  · rename_i hb
    obtain ⟨z,rfl⟩ := hb
    push_cast
    rw [mul_comm, mul_div_cancel_right₀ _ hp,kernel_int]
  · rename_i h
    have hn : wave ((t:ℚ)/b) ≠ 1 := by
      intro he
      obtain ⟨z,hz⟩ := (wave_one_iff _).mp he
      rw [div_eq_iff hp,mul_comm] at hz
      exact h ⟨z,by exact_mod_cast hz⟩
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [kernel_mul,div_mul_cancel₀ _ hp,wave_int,sub_self,zero_mul]

end
end DSA.Small
