/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralSourceSize
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis

@[expose] public section

/-!
# Native satisfiability hypothesis and numerical power bounds
-/

namespace DSA.Hardness.Bit
open Cslib.Complexity Turing.MultiTapeTM
open TimeTransfer (Time BigTime power)
open Triples.ClauseInput (inputSize)

theorem power_decidable {α : Type} {A : Set α} {e : α ↪ List Bool} {μ : α → ℕ}
    {p : ℝ} {T : Time} (hp : 0 ≤ p) (h : Decides A e μ T)
    (ht : BigTime T (power p)) : DecidableInPowerExpTime A e μ p := by
  obtain ⟨u,hu,m,hm⟩ := ht
  obtain ⟨B,hB,hb⟩ := power_bound hp hu
  have raw : DecidableInTimeO A e (fun x => (T (μ x) (e x).length : ℝ)) := h
  refine ⟨⌈B⌉₊,m,raw.mono (2^m) (fun x => ?_) (fun _ => by positivity)⟩
  have cmp : u (μ x) ≤ (⌈B⌉₊ : ℝ) * (μ x + 1 : ℝ)^p := by
    refine (le_abs_self _).trans ((hb _).trans ?_)
    exact mul_le_mul (Nat.le_ceil _) (Real.rpow_le_rpow (by positivity)
      (max_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (le_add_of_nonneg_right zero_le_one)) hp) (by positivity) (by positivity)
  have size : ((e x).length+2 : ℝ)^m ≤ ((2^m : ℕ) : ℝ) * ((e x).length+1 : ℝ)^m := by
    rw [Nat.cast_pow,Nat.cast_ofNat, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (e x).length]) _
  refine (hm _ _).trans (le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [mul_left_comm ((2^m : ℕ) : ℝ)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two cmp)
    size (by positivity) (by positivity)

theorem native_sh (h : Cslib.Complexity.SH) :
    TimeTransfer.SH (Decides SAT encCNF inputSize) := by
  intro δ hδ hd T hdT ht
  have hp := sub_pos.mpr hd
  apply h (1-δ) hp (sub_lt_self _ hδ)
  apply (power_decidable hp.le hdT ht).of_polyTime_linear_reduction
    (f := id) (K := 2) .id' (fun _ => Iff.rfl) _ hp.le
  intro φ
  have := inputSize_native φ
  change inputSize φ ≤ _
  unfold nativeSize at this
  omega

end DSA.Hardness.Bit
