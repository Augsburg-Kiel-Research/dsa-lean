/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralRates

@[expose] public section

/-!
# Nearly linear bounds on powers of the output parameter

Use the nth power of the accuracy denominator as the size parameter
in the peak transfer. No monotonicity of the time exponent is needed.
A finite exceptional value covers denominators zero, one and two.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM TimeTransfer Filter Asymptotics

variable {α β γ : Type} {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → γ} {test : β × γ → Bool} {μ : α → ℕ} {ν : β → ℕ}
    {u : ℕ → ℝ} {A : Set α} {K n p : ℕ} {a b : ℝ}

private noncomputable def lifted (n : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ := by
  classical
  exact if j ≤ 2 then max (u 0) (max (u 1) (u 2))
    else if h : ∃ d : ℕ, d^n = j then u h.choose else 0

private theorem lifted_bound (hn : 0 < n) (d : ℕ) : u d ≤ lifted n u (max 2 (d^n)) := by
  unfold lifted
  split
  · rename_i h
    have le : d ≤ d^n := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Nat.zero_le _
      · simpa using Nat.pow_le_pow_right hd (show 1 ≤ n from hn)
    have small : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases small with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  · rename_i h
    rw [max_eq_right (by omega : 2 ≤ d^n)]
    split
    · rename_i ex
      have eq : ex.choose^n = d^n := ex.choose_spec
      have same : ex.choose = d := by
        rcases lt_trichotomy ex.choose d with lt | eq | gt
        · exact (eq.not_lt (Nat.pow_lt_pow_left lt hn.ne')).elim
        · exact eq
        · exact (eq.not_gt (Nat.pow_lt_pow_left gt hn.ne')).elim
      exact le_of_eq (congrArg u same.symm)
    · rename_i impossible
      exact (impossible ⟨d,rfl⟩).elim

private theorem on_powers {v : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ d : ℕ in atTop, ‖u d‖ ≤ c * ‖v (d^n)‖) :
    ∀ᶠ j : ℕ in atTop, ‖lifted n u j‖ ≤ c * ‖v j‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (2:ℕ), eventually_gt_atTop (N^n)] with j hj high
  rw [lifted,ite_eq_right hj.not_ge]
  split
  · rename_i ex
    have eq : ex.choose^n = j := ex.choose_spec
    have low : N ≤ ex.choose := by
      by_contra! h
      exact high.not_ge (eq.symm.le.trans (Nat.pow_le_pow_left h.le _))
    simpa only [eq] using hN _ low
  · rw [norm_zero]
    exact mul_nonneg hc (norm_nonneg _)

private theorem lifted_big (hn : 0 < n) (hu : u =O[atTop] power b) :
    lifted n u =O[atTop] power (b/n) := by
  obtain ⟨c,hc,h⟩ := hu.exists_pos
  apply IsBigO.of_bound c
  apply on_powers hc.le
  filter_upwards [h.bound] with d hd
  rwa [power,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

private theorem lifted_little (hn : 0 < n)
    (hu : u =o[atTop] (fun d : ℕ => (d : ℝ)^n / (lg d)^a)) :
    lifted n u =o[atTop] scaled a := by
  have pos : 0 < (n : ℝ)^a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  apply isLittleO_iff.mpr
  intro ε hε
  apply on_powers hε.le
  filter_upwards [hu.def (div_pos hε pos)] with d hd
  have e : (d : ℝ)^n / (lg d)^a = (n : ℝ)^a * scaled a (d^n) := by
    have lg_pow : lg (d^n) = n * lg d := by
      rw [lg,lg,Nat.cast_pow,Real.log_pow,mul_div_assoc]
    rw [scaled,quasi,lg_pow,Real.mul_rpow (Nat.cast_nonneg _) (lg_nonneg _),
      Nat.cast_pow,← mul_div_assoc,mul_div_mul_left _ _ pos.ne']
  rwa [e,norm_mul,Real.norm_of_nonneg pos.le,← mul_assoc,div_mul_cancel₀ _ pos.ne'] at hd

private theorem lifted_exp (hn : 0 < n) (hf : Exp f mid out (u ∘ ν)) :
    Exp f mid out (lifted n u ∘ fun y => max 2 (ν y ^ n)) := by
  obtain ⟨k,c,t,s,h,run⟩ := hf
  refine ⟨k,c,t,s,fun y => (h y).trans ?_,run⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (lifted_bound hn (ν y)))
    (by positivity)) (Nat.cast_nonneg _)) le_rfl

private theorem near_bound (hK : 0 < K) (p : ℕ) :
    PeakBound (fun S => max 2 (K*S*(Nat.clog 2 S)^p)) (p : ℝ) := by
  refine ⟨(K:ℝ)*2^p,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with S hS
  have low : 2 ≤ K*S*(Nat.clog 2 S)^p :=
    (hS.trans (Nat.le_mul_of_pos_left _ hK)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.clog_pos (by decide : 1 < 2) hS)))
  refine ⟨le_max_left _ _,?_⟩
  rw [max_eq_right low,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,quasi,Real.rpow_natCast]
  calc
    _ ≤ (K:ℝ)*S*(2*lg S)^p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_bounds hS).2 _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

variable (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out (u ∘ ν))
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (hs : ∀ x, (ν (r x))^n ≤ K * μ x * (Nat.clog 2 (μ x))^p)
    (hK : 0 < K) (hn : 0 < n)
include hr hf ht he hs hK hn

theorem near_sh (hb : 0 ≤ b) (hsmall : b < n) (hu : u =O[atTop] power b)
    (hSH : TimeTransfer.SH (Decides A e μ)) : False := by
  let δ := 1-b/n
  have pos : 0 < δ := sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hn)).mpr hsmall)
  have le : δ ≤ 1 := sub_le_self _ (div_nonneg hb (Nat.cast_nonneg _))
  have rate : lifted n u =O[atTop] power (1-δ) := by
    rw [show 1-δ = b/n from sub_sub_cancel _ _]
    exact lifted_big hn hu
  obtain ⟨T,dec,estimate⟩ := peak_sh (μ := μ)
    (H := fun S => max 2 (K*S*(Nat.clog 2 S)^p)) hr (lifted_exp hn hf) ht he
    (fun x => ⟨le_max_left _ _,max_le_max le_rfl (hs x)⟩) (near_bound hK p) pos le rate
  exact hSH (δ/2) (by positivity) (by linarith) T dec estimate

theorem near_log (ha : 0 ≤ a)
    (hu : u =o[atTop] (fun d : ℕ => (d : ℝ)^n / (lg d)^((p : ℝ)+a)))
    (hLog : LogHard (Decides A e μ) a) : False := by
  obtain ⟨T,dec,estimate⟩ := peak_little (μ := μ)
    (H := fun S => max 2 (K*S*(Nat.clog 2 S)^p)) hr (lifted_exp hn hf) ht he
    (fun x => ⟨le_max_left _ _,max_le_max le_rfl (hs x)⟩) (near_bound hK p)
    (add_nonneg (Nat.cast_nonneg _) ha) (lifted_little hn hu)
  exact hLog T dec estimate

end DSA.Hardness.Bit
