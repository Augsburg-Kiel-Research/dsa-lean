/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxAvailability
public import DSA.SweepWeights

@[expose] public section

/-!
# Integral destinations for boxes

Apply denominator halving to the fractional assignments after grouping.
The selected destination must already have been allowed throughout the
box lifetime. All estimates are in units of height.
-/

namespace DSA.Box.Availability

open Finset

variable {ι γ δ : Type} [Fintype ι] [Fintype γ] [Fintype δ]
  [DecidableEq γ] [DecidableEq δ] {X : Instance ι} {Y : Instance γ}
  {L : δ → ℚ → Prop} {a : ι → δ → ℚ} {b : γ → δ → ℚ} {B : ℚ}

theorem Allocation.round_boxes (hb : Allocation Y L b) (hB : 0 < B)
    (hu : ∀ g, Y.height g = B) :
    ∃ f : γ → δ, (∀ g, eligible Y L g (f g)) ∧ ∀ d t,
      |load Y (fun g => if f g = d then B else 0) t - load Y (fun g => b g d) t| ≤
        (1 + Fintype.card δ) * B := by
  let w := fun g d => b g d / B
  have hw (g : γ) (d : δ) : 0 ≤ w g d := div_nonneg (hb.pos g d) hB.le
  have hs (g : γ) : ∑ d, w g d = 1 := by
    unfold w
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, hb.total, hu, mul_inv_cancel₀ hB.ne']
  obtain ⟨f, hf, he⟩ := Sweep.Pairs.round_fractions Y w hw hs
  refine ⟨f, fun g => hb.allowed g (f g) ?_, ?_⟩
  · intro h
    have := hf g
    simp [w,h] at this
  · intro d t
    have hload (v : γ → ℚ) : load Y v t = ∑ g ∈ Y.live t, v g := by
      rw [Instance.live, sum_filter, load]
    rw [hload, hload]
    have hmul := mul_le_mul_of_nonneg_right (he d t) hB.le
    rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB, sub_mul, sum_mul, sum_mul] at hmul
    simpa [w, ite_mul, div_mul_cancel₀ _ hB.ne'] using hmul

variable {σ : ι → γ} {I P : ℚ}

theorem Errors.integral_transfer (he : Errors X Y σ I P) (ha : Allocation X L a)
    {o : δ} (ho : ∀ t, L o t) (hB : 0 < B) (hu : ∀ g, Y.height g = B) :
    ∃ f : γ → δ, (∀ g, eligible Y L g (f g)) ∧ ∀ d t,
      load Y (fun g => if f g = d then B else 0) t ≤ load X (fun i => a i d) t +
        I + (if d = o then P + Fintype.card δ * (2*I) else 0) + (1 + Fintype.card δ)*B := by
  obtain ⟨b, hb, hload⟩ := he.transfer ha ho
  obtain ⟨f, hf, hround⟩ := hb.round_boxes hB hu
  refine ⟨f, hf, fun d t => ?_⟩
  have hd := (abs_le.mp (hround d t)).2
  linarith [hload d t]

end DSA.Box.Availability
