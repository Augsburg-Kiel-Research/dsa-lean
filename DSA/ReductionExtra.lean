/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionBudget

@[expose] public section

/-!
# Rounding only the additionally tiny requests

At peak one the set of boxes has already been fixed. Among the remaining
labels round those that have become tiny in the trial. Their fractional
assignments are supported on shared destinations.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address Sweep.Seats Time
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {g : Ranked ι → Choice D} {a : ι → Choice D}
    {z : ι → Choice D → ℚ} {i : ι}

abbrev Plan (T : Trial X D H) (g : Ranked ι → Choice D) (z : ι → Choice D → ℚ) :=
  T.NominalPlacement T.root g legal ok (shared D (out D)) z

def additional (T : Trial X D H) := (rest X D).filter fun i => T.rounded.height i ≤ tiny D

theorem flexible_tiny (hh : T.rounded.height i ≤ tiny D) : i ∈ T.root.jobs :=
  (T.flexible i).mpr ((hh.trans (tiny_box T.large)).trans_lt (below_coarse T.large))

theorem additional_mem (hi : i ∈ additional T) : i ∈ T.tinyJobs T.root := by
  have hh := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨flexible_tiny hh,hh⟩

theorem small_trial (T : Trial X D H) (hh : 1 ≤ H) (hi : i ∈ small X D) :
    i ∈ T.tinyJobs T.root ∧ T.rounded.height i = X.height i / scale D H := by
  have he := (div_le_self (X.pos i).le (hh.trans (scale_ge D T.positive.le))).trans (mem_small.mp hi)
  have he' : T.rounded.height i = X.height i / scale D H := ite_eq_left he
  exact ⟨mem_filter.mpr ⟨flexible_tiny (he'.le.trans he),he'.le.trans he⟩,he'⟩

theorem round_additional (h : Plan T g z) :
    ∃ f : ι → Dest D, (∀ i ∈ additional T, 0 < z i (shared D (f i))) ∧ ∀ d t,
      (∑ i ∈ active T.rounded (additional T) t, if f i = d then T.rounded.height i else 0) ≤
        (1+error D/16) * (∑ i ∈ active T.rounded (additional T) t, z i (shared D d)) +
          extraCost D := by
  let w (i : ι) (d : Dest D) := z i (shared D d) / T.rounded.height i
  have hn (i : ι) (_ : i ∈ additional T) (d : Dest D) : 0 ≤ w i d :=
    div_nonneg (h.nonneg i _) (T.rounded.pos i).le
  have he (i : ι) (hi : i ∈ additional T) : ∑ d, w i d = 1 := by
    have hu := (h.allocation (shared_tiny T.large)).total ⟨i,additional_mem hi⟩
    simp only [w,div_eq_mul_inv,← sum_mul]
    change (∑ d, z i (shared D d)) = T.rounded.height i at hu
    rw [hu,mul_inv_cancel₀ (T.rounded.pos _).ne']
  have ht := error_pos T.large
  let : Nonempty (Dest D) := ⟨out D⟩
  have hd := Sweep.arbitrary_discrepancy T.rounded (additional T) w hn he
  obtain ⟨f,hf,hr⟩ := Sweep.weighted_rounding T.rounded (tiny_pos T.large).le
    (fun i hi => (mem_filter.mp hi).2) (show 0 < error D/16 by positivity) hn
    (by positivity) hd
  refine ⟨f,fun i hi => (div_pos_iff_of_pos_right (T.rounded.pos i)).mp (hf i hi),?_⟩
  intro d t
  have hh := hr d t
  have hx (i : ι) : T.rounded.height i * w i d = z i (shared D d) :=
    mul_div_cancel₀ _ (T.rounded.pos i).ne'
  simp only [Sweep.demand,hx,Dest,Fintype.card_fin] at hh
  rw [active,sum_filter,sum_filter]
  exact hh

def Chosen (T : Trial X D H) (z : ι → Choice D → ℚ) (x : ι → Choice D) : Prop :=
  (∀ i ∈ T.root.jobs, 0 < z i (x i)) ∧ ∀ t d,
    (∑ i ∈ active T.rounded (additional T) t, if x i = shared D d then T.rounded.height i else 0) ≤
      (1+error D/16) * (∑ i ∈ active T.rounded (additional T) t, z i (shared D d)) +
        extraCost D

theorem choose_individuals (h : Plan T g z) :
    ∃ x : ι → Choice D, Chosen T z x := by
  obtain ⟨f,hf,hr⟩ := round_additional h
  have hp (i : ι) : ∃ c, 0 < z i c := by
    by_contra! hh
    exact (T.rounded.pos i).not_ge ((h.total i).symm.le.trans (sum_nonpos fun d _ => hh d))
  let x (i : ι) := if i ∈ additional T then shared D (f i) else (hp i).choose
  refine ⟨x,fun i _ => ?_,fun t d => le_trans (le_of_eq ?_) (hr d t)⟩
  · unfold x
    split
    · exact hf _ (by assumption)
    · exact (hp i).choose_spec
  · exact sum_congr rfl fun _ hi => by
      simp only [x,ite_eq_left (mem_filter.mp hi).1,(shared D).injective.eq_iff]

end DSA.Reduction
