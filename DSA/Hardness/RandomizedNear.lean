/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RandomizedSAT
import all DSA.Hardness.BitGeneralNear

@[expose] public section

/-!
# Near-linear images of a deterministic preprocessing step

The padding for width three maintains exactly the same numerical scale
as in the deterministic estimates. No monotonicity of the solver's
exponent is required.
-/

namespace DSA.Hardness.Randomized
open Cslib Turing.MultiTapeTM TimeTransfer Filter Asymptotics
open Bit (lifted lifted_bound lifted_big lifted_little near_bound)

variable {α β γ : Type} {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → ProbComp γ} {test : β × γ → Bool} {μ : α → ℕ} {ν : β → ℕ}
    {u : ℕ → ℝ} {A : Set α} {K n p : ℕ} {a b : ℝ}

private theorem lifted_exp (hn : 0 < n) (hf : Exp f mid out (u ∘ ν)) :
    Exp f mid out (lifted n u ∘ fun y => max 2 (ν y ^ n)) := by
  obtain ⟨k,c,t,h,run⟩ := hf
  refine ⟨k,c,t,fun y => (h y).trans ?_,run⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two (lifted_bound hn (ν y)))
    (by positivity)) (Nat.cast_nonneg _)) le_rfl

variable (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out (u ∘ ν))
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, Success (f (r x)) (fun y => (x ∈ A ↔ test (r x,y) = true)))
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

end DSA.Hardness.Randomized
