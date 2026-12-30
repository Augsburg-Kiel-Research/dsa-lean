/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallSignal
public import DSA.SmallProducts

@[expose] public section

/-!
# Variance and mean for the selected products

The total power is bounded by the gcd sum over all pairs. The
cancellation of the powers of q is kept explicit.
-/
namespace DSA.Small
open Finset
noncomputable section

variable {B : Finset ℕ} {u b c q : ℕ}

theorem weight_nonneg (b : ℕ) (x : ℚ) : 0 ≤ weight b x := by
  unfold weight; split <;> positivity

theorem coeff_square (B : Finset ℕ) (u : ℕ) (x : ℚ) :
    ‖coeff B u x‖^2 * (q:ℝ)^4 =
      ∑ b ∈ B, ∑ c ∈ B, (weight b x * (q:ℝ)^2) * (weight c x * (q:ℝ)^2) * ‖kernel u x‖^2 := by
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_kernel_neg,mul_pow,sq_abs]
  simp only [← sum_mul,← mul_sum]
  ring

theorem overlap_power (hb : 0 < b) (hb' : q^2 ≤ b) (hc : 0 < c) (hc' : q^2 ≤ c) (u : ℕ) :
    ∑ x ∈ spectrum B, (weight b x * (q:ℝ)^2) * (weight c x * (q:ℝ)^2) * ‖kernel u x‖^2 ≤
      (u:ℝ) * b.gcd c := by
  have hw (a : ℕ) (ha : 0 < a) (ha' : q^2 ≤ a) (x : ℚ) :
      weight a x * (q:ℝ)^2 ≤ 1 := by
    unfold weight
    split
    · rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast ha : (0:ℝ) < a),mul_one]
      exact_mod_cast ha'
    · simp
  apply le_trans _ (cross_square hb hc u)
  have he (x : ℚ) (_ : x ∈ spectrum B)
      (hne : (weight b x * (q:ℝ)^2) * (weight c x * (q:ℝ)^2) * ‖kernel u x‖^2 ≠ 0) :
      x ∈ modes b ∩ modes c := by
    exact mem_inter.mpr ⟨by by_contra h; simp [weight,h] at hne,
      by by_contra h; simp [weight,h] at hne⟩
  rw [← sum_filter_of_ne he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show (spectrum B).filter (· ∈ modes b ∩ modes c) ⊆ modes b ∩ modes c from
      fun _ h => (mem_filter.mp h).2) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro x _
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact (mul_le_of_le_one_left (mul_nonneg (weight_nonneg _ _) (sq_nonneg _))
    (hw _ hb hb' x)).trans (hw _ hc hc' x)

theorem power_sum (hp : ∀ b ∈ B, 0 < b ∧ q^2 ≤ b) (u : ℕ) :
    (∑ x ∈ spectrum B, ‖coeff B u x‖^2) * (q:ℝ)^4 ≤
      u * (↑(∑ b ∈ B, ∑ c ∈ B, b.gcd c):ℝ) := by
  rw [sum_mul]
  simp only [coeff_square,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  rw [sum_comm]
  exact sum_le_sum fun c hc => overlap_power (hp b hb).1 (hp b hb).2 (hp c hc).1 (hp c hc).2 _

theorem product_power (hq : 0 < q) (u : ℕ) :
    ∑ x ∈ spectrum (products q), ‖coeff (products q) u x‖^2 ≤
      80 * (u:ℝ) * (q.log2+1) := by
  have hb (b : ℕ) (h : b ∈ products q) : 0 < b ∧ b ≤ 4*q^2 :=
    ⟨(pow_pos hq 2).trans_le (products_bounds b h).1,(products_bounds b h).2⟩
  have hn : 4*q^2 ≤ 2^(2 + (q.log2+1)*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left Nat.lt_log2_self.le 2)
  have hg := gcd_total hb _ hn
  have hk : (∑ b ∈ products q, ∑ c ∈ products q, b.gcd c) ≤ 80 * (q.log2+1) * q^4 := by
    apply hg.trans
    have := Nat.mul_le_mul_left ((4*q^2)^2) (show 2 + (q.log2+1)*2 + 1 ≤ 5*(q.log2+1) by omega)
    exact this.trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (q:ℝ)^4 by positivity)
  have hp := power_sum (q := q) (B := products q)
    (fun b h => ⟨(hb b h).1,(products_bounds b h).1⟩) u
  exact hp.trans ((mul_le_mul_of_nonneg_left (show (↑(∑ b ∈ products q, ∑ c ∈ products q, b.gcd c):ℝ)
    ≤ 80*((q.log2:ℝ)+1)*q^4 by exact_mod_cast hk) (Nat.cast_nonneg u)).trans_eq (by ring))

theorem product_mean (hq : 0 < q) (u : ℕ) :
    (u:ℝ) ≤ 96 * (q.log2+1) * mean (products q) u := by
  have hb (b : ℕ) (h : b ∈ products q) : 0 < b ∧ b ≤ 4*q^2 :=
    ⟨(pow_pos hq 2).trans_le (products_bounds b h).1,(products_bounds b h).2⟩
  have hs : (q:ℝ)^2 ≤ (products q).card * (24*((q.log2:ℝ)+1)) := by
    exact_mod_cast products_size hq
  have hm := mean_bound hb u
  push_cast at hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (q:ℝ)^2 by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg u)
    _ = (products q).card * (u:ℝ) * (24*((q.log2:ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 24*((q.log2:ℝ)+1))
    _ = _ := by ring

end
end DSA.Small
