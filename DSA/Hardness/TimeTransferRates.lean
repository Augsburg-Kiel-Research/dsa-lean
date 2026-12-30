/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TimeTransfer

@[expose] public section

/-!
# Exponent estimates after substitution

These inequalities do not require monotonicity of the time bound,
including the inner exponent of a doubly exponential running time.
-/

namespace DSA.Hardness.TimeTransfer

open Filter Asymptotics
noncomputable section

def shRate (C : ℕ) (δ : ℝ) (d : ℕ) := (X C d)^(1-δ)
def doubleRate (g : ℕ → ℝ) (d : ℕ) := (2 : ℝ)^(g d)

variable {C : ℕ} {a p δ : ℝ} {g : ℕ → ℝ}

theorem sh_est (hC : 0 < C) (hδ : δ ≤ 1) :
    (shRate C δ ∘ denom C) =O[atTop] power (1-δ) := by
  apply IsBigO.of_bound ((2 : ℝ)^(1-δ))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with S hS
  have x := X_bounds hC hS
  have hx : 0 ≤ X C (denom C S) := (Nat.cast_nonneg _).trans x.1
  simp only [Function.comp_apply,shRate,power,Real.norm_of_nonneg (Real.rpow_nonneg hx _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow hx x.2.le (sub_nonneg.mpr hδ)

theorem qp_est (C : ℕ) (hp : 0 ≤ p) :
    (power p ∘ denom C) =O[atTop] quasi p := by
  apply IsBigO.of_bound ((2*(C : ℝ))^p)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with S hS
  have hl := zero_le_one.trans (lg_one hS)
  simp only [Function.comp_apply,quasi,power,Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← Real.mul_rpow (by positivity) hl]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (denom_bounds C hS).2 hp

theorem log_est (hC : 0 < C) (ha : 0 ≤ a) :
    (parameter C a ∘ denom C) =O[atTop] scaled a := by
  apply IsBigO.of_bound (2/(C : ℝ)^a)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with S hS
  have hl := zero_le_one.trans (lg_one hS)
  have lp : 0 ≤ scaled a S := div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hl _)
  have xp : 0 ≤ parameter C a (denom C S) := by unfold parameter X; positivity
  rw [Function.comp_apply,Real.norm_of_nonneg xp,Real.norm_of_nonneg lp,div_mul_eq_mul_div]
  exact (parameter_bounds hC hS ha).2.le

theorem weak_pointwise (hC : 0 < C) (hp : 0 < p)
    (hg : g =o[atTop] (fun n : ℕ => (n : ℝ))) :
    ∀ᶠ S : ℕ in atTop, doubleRate g (denom C S) ≤ (S : ℝ)^p := by
  have hc : 0 < 2*(C : ℝ) := by positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tends hC).eventually (hg.def (div_pos hp hc))] with S hS h
  simp only [Real.norm_eq_abs, Nat.abs_cast] at h
  calc
    _ ≤ (2 : ℝ)^(p / (2*C) * (2*C*lg S)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left
          (denom_bounds C hS).2 (div_pos hp hc).le))
    _ = _ := by
      rw [← mul_assoc,div_mul_cancel₀ _ hc.ne',mul_comm,Real.rpow_mul zero_le_two,
        exp_lg (by omega)]

theorem weak_est (hC : 0 < C) (hp : 0 < p)
    (hg : g =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (doubleRate g ∘ denom C) =O[atTop] power p := by
  apply IsBigO.of_bound'
  filter_upwards [weak_pointwise hC hp hg] with S h
  rw [Function.comp_apply,doubleRate,power,Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact h

/-- Subtracting more than every fixed multiple of log d is enough
for every fixed logarithmic divisor. -/
theorem superlog (C : ℕ) (a : ℝ) (hg : ∀ c : ℝ, ∀ᶠ d : ℕ in atTop, c*lg d ≤ g d) :
    doubleRate (fun d => (d : ℝ)/C - g d) =o[atTop] parameter C a := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop (max 1 N),hg (a+1)] with d hd h
  have pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 1 / ε ≤ (d : ℝ) := hN.le.trans (Nat.cast_le.mpr (by omega))
  have inv : 1 / (d : ℝ) ≤ ε := (div_le_iff₀ pos).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hc)
  have xp : 0 ≤ parameter C a d := by unfold parameter X; positivity
  have dp : 0 ≤ doubleRate (fun d => (d : ℝ)/C - g d) d := by unfold doubleRate; positivity
  rw [Real.norm_of_nonneg xp,Real.norm_of_nonneg dp]
  calc
    _ ≤ (2 : ℝ)^((d : ℝ)/C - (a+1)*lg d) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_left h _)
    _ = 1/(d : ℝ) * parameter C a d := by
      rw [Real.rpow_sub zero_lt_two,mul_comm (a+1),Real.rpow_mul zero_le_two,
        exp_lg (by omega),Real.rpow_add pos,Real.rpow_one,div_mul_eq_div_div]
      unfold parameter X
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right inv xp

end
end DSA.Hardness.TimeTransfer
