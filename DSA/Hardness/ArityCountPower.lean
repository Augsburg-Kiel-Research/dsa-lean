/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace DSA.Hardness.Triples.ArityPadding
open Filter Asymptotics

/-- The ceiling of the inverse gap would not always give strict
separation. Taking one more than its floor does. -/
noncomputable def multiplier (t : ℕ) (β : ℝ) (b : ℕ) :=
  ⌊(Arity.denominator t : ℝ) / fraction β (factor t) b⌋₊ + 1

theorem multiplier_spec (t : ℕ) {β : ℝ} (hβ : 0 < β) (b : ℕ) :
    0 < multiplier t β b ∧
    (Arity.denominator t : ℝ) < multiplier t β b * fraction β (factor t) b := by
  refine ⟨Nat.succ_pos _, (div_lt_iff₀ (fraction_pos hβ (factor_pos t) b)).mp ?_⟩
  rw [multiplier,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- Absorb the logarithmic overhead and the constant in an eventual
bound on the denominator of the approximation parameter. The estimate
is uniform in all denominators meeting that bound. -/
theorem power_saving {n : ℕ} {η A : ℝ} (p : ℝ) (hA : 0 < A)
    (hη : 0 < η) (hn : η ≤ (n : ℝ)) :
    ∀ᶠ S : ℕ in atTop, ∀ d : ℕ, (d : ℝ)^n ≤ A*S*(Real.log S)^p →
      (d : ℝ)^((n : ℝ)-η) ≤ (S : ℝ)^((1 : ℝ)-η/(2*n)) := by
  have pos := hη.trans_le hn
  let α := 1-η/n
  let δ := η/(2*n)
  have ha : 0 ≤ α := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using hn))
  have hd : 0 < δ := by unfold δ; positivity
  have log := (isLittleO_log_rpow_rpow_atTop (p*α) hd).def
    (show 0 < (A^α)⁻¹ by positivity)
  have ev : ∀ᶠ S : ℕ in atTop, ‖(Real.log (S : ℝ))^(p*α)‖ ≤
      (A^α)⁻¹ * ‖(S : ℝ)^δ‖ :=
    tendsto_natCast_atTop_atTop.eventually log
  filter_upwards [ev,eventually_ge_atTop (1 : ℕ)] with S h hS
  have sp : 0 < (S : ℝ) := by exact_mod_cast hS
  have lp : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by exact_mod_cast hS)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg lp _),
    Real.norm_of_nonneg (Real.rpow_nonneg sp.le _)] at h
  have small := (le_inv_mul_iff₀ (by positivity : 0 < A^α)).mp h
  intro d bound
  have e : (n : ℝ)-η = n*α := by unfold α; field_simp
  calc
    _ = ((d : ℝ)^n)^α := by rw [e,Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    _ ≤ (A*S*(Real.log S)^p)^α := Real.rpow_le_rpow (by positivity) bound ha
    _ = (S : ℝ)^α * (A^α * (Real.log S)^(p*α)) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg lp _),Real.mul_rpow hA.le sp.le,
        Real.rpow_mul lp]
      ring
    _ ≤ (S : ℝ)^α * (S : ℝ)^δ := mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by
      rw [← Real.rpow_add sp, show α+δ = 1-η/(2*n) by unfold α δ; ring]

/-- The saving for the actual denominator `C * side t (n*M)`, where
`n` is the fixed repetition count and `M` the source clause count. -/
theorem parameter_saving (t : ℕ) {n C : ℕ} (hn : 0 < n) (hc : 0 < C)
    {η A : ℝ} (p : ℝ) (hA : 0 < A) (hη : 0 < η) (ht : η ≤ (t : ℝ)+2) :
    ∀ᶠ S : ℕ in atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ A*S*(Real.log S)^p →
      ((C*side t (n*M) : ℕ) : ℝ)^((t : ℝ)+2-η) ≤ (S : ℝ)^(1-η/(2*((t : ℝ)+2))) := by
  let c := C^(t+2)*factor t*n
  have pos : 0 < c := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hc) (factor_pos t)) hn
  have h := power_saving (n := t+2) p (mul_pos (Nat.cast_pos.mpr pos) hA) hη
    (by push_cast; exact ht)
  push_cast at h
  filter_upwards [h] with S hS
  intro M hm bound
  apply hS
  have le : (C*side t (n*M))^(t+2) ≤ c*M := by
    unfold c
    rw [Nat.mul_assoc _ n M]
    exact accuracy t (Nat.mul_pos hn hm) _
  calc
    _ ≤ (c : ℝ)*M := by exact_mod_cast le
    _ ≤ (c : ℝ)*(A*S*(Real.log S)^p) := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
    _ = _ := by ring

end DSA.Hardness.Triples.ArityPadding
