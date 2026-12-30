/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallParseval

@[expose] public section

/-!
# Detecting empty windows by a centered exponential sum

If the last u positions at t contain no multiple of any b in B, the
signal takes exactly the negative of its mean. We sum on the union of
the nonzero frequency grids, counting each coincident frequency once.
-/
namespace DSA.Small
open Finset
noncomputable section

def weight (b : ℕ) (x : ℚ) : ℝ := if x ∈ modes b then 1/(b:ℝ) else 0

def coeff (B : Finset ℕ) (u : ℕ) (x : ℚ) : ℂ :=
  (↑(∑ b ∈ B, weight b x) : ℂ) * kernel u (-x)

def mean (B : Finset ℕ) (u : ℕ) : ℝ := ∑ b ∈ B, (u:ℝ) / b

def Miss (B : Finset ℕ) (u t : ℕ) : Prop :=
  ∀ b ∈ B, ∀ r < u, ¬ (b:ℤ) ∣ (t:ℤ) - r

variable {B : Finset ℕ} {u t b : ℕ}

theorem miss_grid (hb : 0 < b) (h : ∀ r < u, ¬ (b:ℤ) ∣ (t:ℤ)-r) :
    ∑ x ∈ grid b, kernel u (-x) * wave (x*t) = 0 := by
  unfold kernel
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  have he (x : ℚ) : wave (-x*r) * wave (x*t) = wave (x*(↑((t:ℤ)-r))) := by
    rw [← wave_add]
    push_cast
    congr 1
    ring
  simp only [he]
  rw [grid_sum hb,ite_eq_right (h r (mem_range.mp hr))]

theorem miss_modes (hb : 0 < b) (h : ∀ r < u, ¬ (b:ℤ) ∣ (t:ℤ)-r) :
    ∑ x ∈ modes b, kernel u (-x) * wave (x*t) = -(u:ℂ) := by
  have he := (sum_erase_add (grid b) (fun x => kernel u (-x) * wave (x*t))
    (grid_origin hb)).trans (miss_grid hb h)
  apply eq_neg_of_add_eq_zero_left
  simpa only [modes,neg_zero,zero_mul,wave_zero,mul_one,show kernel u 0 = u by simp [kernel]] using he

theorem miss_signal (hp : ∀ b ∈ B, 0 < b) (h : Miss B u t) :
    signal (spectrum B) (coeff B u) t = -(↑(mean B u) : ℂ) := by
  unfold signal coeff mean
  simp only [Complex.ofReal_sum,sum_mul,← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  have hs : modes b ⊆ spectrum B := fun _ hx => mem_biUnion.mpr ⟨b,hb,hx⟩
  have he : (spectrum B).filter (· ∈ modes b) = modes b :=
    Finset.ext (fun x => by rw [mem_filter]; exact and_iff_right_of_imp (fun h => hs h))
  calc
    _ = ∑ x ∈ (spectrum B).filter (· ∈ modes b),
          (1/(b:ℂ)) * (kernel u (-x) * wave (x*t)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ modes b <;> simp [hx,weight,mul_assoc]
    _ = _ := by
      rw [he,← mul_sum,miss_modes (hp b hb) (h b hb)]
      push_cast
      ring

theorem mean_bound {M : ℕ} (hb : ∀ b ∈ B, 0 < b ∧ b ≤ M) (u : ℕ) :
    (B.card:ℝ) * u ≤ M * mean B u := by
  rw [mean,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b h
  have hp : (0:ℝ) < b := by exact_mod_cast (hb b h).1
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm (u:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hb b h).2) (Nat.cast_nonneg _)

theorem signal_mean (hp : ∀ b ∈ B, 0 < b) (h : Miss B u t) :
    ‖signal (spectrum B) (coeff B u) t‖^2 = (mean B u)^2 := by
  rw [miss_signal hp h,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end
end DSA.Small
