/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralSourceSize

@[expose] public section

/-!
# Power savings under polynomial growth of the accuracy denominator

If the nth power of the output denominator is bounded by an input
polynomial of degree p, a time exponent of order d^b transfers to
order S^(bp/n). This works also when denominators remain bounded.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM TimeTransfer Filter Asymptotics

variable {α β γ : Type} {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → γ} {test : β × γ → Bool} {μ : α → ℕ} {ν : β → ℕ}
    {u : ℕ → ℝ} {A : Set α} {K n p : ℕ} {b q : ℝ}

private theorem raised_bound {d S : ℕ} (hs : d^n ≤ K*(S+1)^p) (hK : 0 < K)
    (hn : 0 < (n : ℝ)) (hb : 0 ≤ b) (hq : b*p/n ≤ q) :
    (max 1 (d : ℝ))^b ≤ (K : ℝ)^(b/n) * ((S : ℝ)+1)^q := by
  have ds : (max 1 (d : ℝ))^n ≤ (K : ℝ) * ((S : ℝ)+1)^p := by
    have le : (max 1 d)^n ≤ K*(S+1)^p := by
      rcases le_total 1 d with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h,one_pow]
        exact Nat.mul_pos hK (Nat.pow_pos (Nat.succ_pos _))
    exact_mod_cast le
  calc
    _ = ((max 1 (d : ℝ))^n)^(b/n) := by
      rw [← Real.rpow_natCast_mul (by positivity),mul_div_cancel₀ _ hn.ne']
    _ ≤ ((K : ℝ) * ((S : ℝ)+1)^p)^(b/n) :=
      Real.rpow_le_rpow (by positivity) ds (div_nonneg hb hn.le)
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
        ← mul_div_assoc,mul_comm (p : ℝ) b]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) hq) (by positivity)

private theorem shifted_power {C : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) :
    (fun S : ℕ => C * ((S : ℝ)+1)^q) =O[atTop] power q := by
  apply IsBigO.of_bound (C*2^q)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with S hS
  have one : 1 ≤ (S : ℝ) := by exact_mod_cast hS
  rw [power,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    mul_assoc,← Real.mul_rpow zero_le_two (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hq) hC

section
variable (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out (u ∘ ν))
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (hs : ∀ x, (ν (r x))^n ≤ K * (μ x+1)^p) (hK : 0 < K)
include hr hf ht he hs hK

theorem power_transfer (hn : 0 < n) (hb : 0 ≤ b) (hq : b*p/n ≤ q)
    (hu : u =O[atTop] power b) :
    ∃ T, Decides A e μ T ∧ BigTime T (power q) := by
  obtain ⟨B,hB,upper⟩ := power_bound hb hu
  have hq' : 0 ≤ q := le_trans (by positivity) hq
  have rate := shifted_power (C := B*(K:ℝ)^(b/n)) (by positivity) hq'
  apply big_transfer hr hf ht he _ rate
  intro x
  have h := raised_bound (hs x) hK (Nat.cast_pos.mpr hn) hb hq
  refine (le_abs_self _).trans ((upper _).trans ?_)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h hB).trans (le_abs_self _)

/-- A loss in the polynomial degree is permissible whenever bp < n.
The intervening exponent is strictly positive even for b = 0. -/
theorem power_output (hb : 0 ≤ b) (hsmall : b*p < n) (hu : u =O[atTop] power b)
    (hSH : TimeTransfer.SH (Decides A e μ)) : False := by
  have hn : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hsmall
  have lt : b*p/n < 1 := (div_lt_one hn).mpr hsmall
  have nonneg : 0 ≤ b*p/n := by positivity
  let δ := (1-b*p/n)/2
  have hi : b*p/n ≤ 1-δ := by dsimp [δ]; linarith
  obtain ⟨T,dec,rate⟩ := power_transfer hr hf ht he hs hK (Nat.cast_pos.mp hn) hb hi hu
  exact hSH δ (by dsimp [δ]; linarith) (by dsimp [δ]; linarith) T dec rate

end

/-- Select a fixed depth overcoming any fixed polynomial blowup. -/
theorem sublinear_arity (g : ℕ → ℝ) (hg : g =o[atTop] (fun k : ℕ => (k : ℝ)))
    {p : ℕ} (hp : 0 < p) : ∃ t : ℕ, g (11*t+6)*p < (t:ℝ)+2 := by
  have pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hg.def (show 0 < (1/11 : ℝ)/p by positivity))
  have b := ht (11*t+6) (by omega)
  simp only [Real.norm_eq_abs,Nat.abs_cast] at b
  push_cast at b
  refine ⟨t,?_⟩
  calc
    _ ≤ ((1/11 : ℝ)/p * (11*t+6))*p :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans b) pos.le
    _ = (1/11 : ℝ)*(11*t+6) := by rw [mul_right_comm,div_mul_cancel₀ _ pos.ne']
    _ < _ := by linarith

end DSA.Hardness.Bit
