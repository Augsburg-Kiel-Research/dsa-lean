/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionExtra

@[expose] public section

/-!
# Transferring the fixed boxes to a trial

Apply compression in peak units, with exactly the availability constraints
of this trial. Divide the resulting load by the trial scale. Only the
originally grouped requests enter this part of the estimate.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address Sweep.Seats Time Box.Availability

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {g : Ranked ι → Choice D} {a : ι → Choice D}
    {z : ι → Choice D → ℚ} {Y : Instance γ}

noncomputable def peakShares (_T : Trial X D H) (z : ι → Choice D → ℚ) (i : ι) (d : Dest D) :=
  if X.height i ≤ tiny D then scale D H * z i (shared D d)
  else if d = out D then X.height i else 0

theorem peak_allocation (h : Plan T g z) (hh : 1 ≤ H) :
    Allocation X (T.available T.root (shared D) (out D) z) (peakShares T z) := by
  constructor
  · intro i d
    unfold peakShares
    split
    · exact mul_nonneg T.scale_pos.le (h.nonneg _ _)
    · split <;> first | exact (X.pos _).le | exact le_rfl
  · intro i
    by_cases hi : X.height i ≤ tiny D
    · obtain ⟨hm,he⟩ := small_trial T hh (mem_small.mpr hi)
      have hr := (h.allocation (shared_tiny T.large)).total ⟨i,hm⟩
      change (∑ d, z i (shared D d)) = T.rounded.height i at hr
      simp only [peakShares,hi,↓reduceIte,← mul_sum,hr,he,mul_div_cancel₀ _ T.scale_pos.ne']
    · simp [peakShares,hi]
  · intro i d hn t ht
    by_cases hi : X.height i ≤ tiny D
    · refine Or.inr ⟨i,(small_trial T hh (mem_small.mpr hi)).1,ht,
        lt_of_le_of_ne (h.nonneg i _) (fun he => hn ?_)⟩
      simp [peakShares,hi,← he]
    · exact Or.inl (by_contra fun hd => hn (by simp [peakShares,hi,hd]))

variable [Fintype γ]

def Routed (T : Trial X D H) (z : ι → Choice D → ℚ) (Y : Instance γ) (f : γ → Dest D) :=
  (∀ b, eligible Y (T.available T.root (shared D) (out D) z) b (f b)) ∧ ∀ d t,
    load Y (fun b => if f b = d then Y.height b / scale D H else 0) t ≤
      (∑ i ∈ active T.rounded (small X D) t, z i (shared D d)) + roundingCost D

theorem route_boxes (hc : Box.Compressed X (tau D) (small X D) Y)
    (h : Plan T g z) (hh : 1 ≤ H) : ∃ f, Routed T z Y f := by
  classical
  have ht := tau_pos T.large
  have hs := T.scale_pos
  obtain ⟨b,hb,hb'⟩ := hc.transfer (peak_allocation h hh) (o := out D) (fun _ => Or.inl rfl)
  obtain ⟨f,hf,hr⟩ := hb.round_boxes (by positivity : 0 < tau D ^ 18) hc.height
  refine ⟨f,hf,?_⟩
  intro d t
  have hd := (abs_le.mp (hr d t)).2
  have hb₁ := hb' d t
  have he : (∑ i ∈ Box.here X (small X D) t, peakShares T z i d) =
      scale D H * ∑ i ∈ active T.rounded (small X D) t, z i (shared D d) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ hi => ite_eq_left (mem_small.mp (mem_filter.mp hi).1)
  rw [he] at hb₁
  rw [Fintype.card_fin] at hb₁ hd
  have hu : load Y (fun b => if f b = d then Y.height b / scale D H else 0) t =
      load Y (fun b => if f b = d then tau D ^ 18 else 0) t / scale D H := by
    simp only [Box.Availability.load,hc.height,div_eq_mul_inv,sum_mul,ite_mul,zero_mul]
  rw [hu,div_le_iff₀' hs,mul_add]
  have hp : 0 ≤ roundingCost D := by unfold roundingCost; positivity
  have hl := le_mul_of_one_le_left hp (hh.trans (scale_ge D T.positive.le))
  refine le_trans ?_ (add_le_add_right hl _)
  unfold roundingCost
  linarith

end DSA.Reduction
