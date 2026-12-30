/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionBoxes

@[expose] public section

/-!
# Adding the charges for the two sets of requests

We count the flexible individuals at their chosen destinations and keep
the old fractional charges for the members of boxes. This sum differs
from the restored load only on the additionally tiny requests.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address Sweep.Seats Time
open scoped Classical

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {g : Ranked ι → Choice D} {a x : ι → Choice D}
    {z : ι → Choice D → ℚ} {Y : Instance γ} {i : ι} {t : ℚ}

noncomputable def selected (T : Trial X D H) (a x : ι → Choice D) (i : ι) :=
  if i ∈ T.root.jobs then x i else a i

noncomputable def charge (T : Trial X D H) (a x : ι → Choice D) (d : Dest D) (i : ι) :=
  if selected T a x i = shared D d then T.rounded.height i else 0

noncomputable def bill (T : Trial X D H) (a x : ι → Choice D)
    (z : ι → Choice D → ℚ) (d : Dest D) (i : ι) :=
  if X.height i ≤ tiny D then z i (shared D d) else charge T a x d i

theorem bill_split (d : Dest D) :
    (∑ i ∈ active T.rounded (rest X D) t, charge T a x d i) +
      (∑ i ∈ active T.rounded (small X D) t, z i (shared D d)) =
      ∑ i ∈ active T.rounded univ t, bill T a x z d i := by
  let w (i : ι) := if T.rounded.Active i t then bill T a x z d i else 0
  rw [active,active,active,sum_filter,sum_filter,sum_filter]
  symm
  rw [← sum_filter_add_sum_filter_not univ (fun i => X.height i ≤ tiny D) w,add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ hm => by simp only [w,bill,ite_eq_right (mem_filter.mp hm).2])
    (sum_congr rfl fun _ hm => by simp only [w,bill,ite_eq_left (mem_filter.mp hm).2])

theorem bill_flexible (hg : T.GridPlacement g a) (hh : 1 ≤ H) (d : Dest D) :
    (∑ i ∈ active T.rounded univ t, bill T a x z d i) =
      ∑ i ∈ active T.rounded T.root.jobs t, bill T a x z d i := by
  symm
  refine sum_subset (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) ?_
  intro i hi hn
  have ho : i ∉ T.root.jobs := fun hm => hn (mem_filter.mpr ⟨hm,(mem_filter.mp hi).2⟩)
  have he : ¬ X.height i ≤ tiny D := fun he => ho (mem_filter.mp
    (small_trial T hh (mem_small.mpr he)).1).1
  rw [bill,ite_eq_right he,charge,selected,ite_eq_right ho]
  exact ite_eq_right (hg.explicit i ho ((number D).symm d))

theorem bill_limit (hp : Plan T g z) (hx : Chosen T z x) (t : ℚ) (d : Dest D) :
    (∑ i ∈ active T.rounded T.root.jobs t, bill T a x z d i) ≤
      (1+error D/16) * (∑ i ∈ active T.rounded T.root.jobs t, z i (shared D d)) +
        extraCost D := by
  let B := active T.rounded (additional T) t
  let A := active T.rounded T.root.jobs t
  have sub : B ⊆ A := fun _ hi => mem_filter.mpr
    ⟨(mem_filter.mp (additional_mem (mem_filter.mp hi).1)).1,(mem_filter.mp hi).2⟩
  have he : (∑ i ∈ B, bill T a x z d i) =
      ∑ i ∈ B, if x i = shared D d then T.rounded.height i else 0 := by
    refine sum_congr rfl fun i hi => ?_
    have hr := mem_rest.mp (mem_filter.mp (mem_filter.mp hi).1).1
    rw [bill,ite_eq_right hr.not_ge,charge,selected,ite_eq_left (mem_filter.mp (sub hi)).1]
  have ho : (∑ i ∈ A \ B, bill T a x z d i) ≤
      (1+error D/16) * (∑ i ∈ A \ B, z i (shared D d)) := by
    apply le_trans _ (le_mul_of_one_le_left (sum_nonneg fun _ _ => hp.nonneg _ _)
      (le_add_of_nonneg_right (div_nonneg (error_pos T.large).le (by norm_num))))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hj,ht⟩ := mem_filter.mp hi
    unfold bill
    split
    · exact le_rfl
    rename_i hr
    have hu : tiny D < T.rounded.height i :=
      lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_rest.mpr (not_le.mp hr),hl⟩,ht⟩)
    obtain ⟨j,hj'⟩ := hp.single i hu
    have hjx := hx.1 i hj
    have eq : j = x i := by
      by_contra hn
      rw [hj',ite_eq_right hn] at hjx
      exact lt_irrefl _ hjx
    rw [charge,selected,ite_eq_left hj,hj',eq]
  rw [← sum_sdiff sub,← sum_sdiff sub (f := fun i => z i (shared D d)),he,mul_add,add_assoc]
  exact add_le_add ho (hx.2 t d)

variable [Fintype γ] {f : γ → Dest D}

theorem cell_cost (hg : T.GridPlacement g a) (hh : 1 ≤ H)
    (hp : Plan T g z) (hx : Chosen T z x) (hf : Routed T z Y f)
    (ht : t ∈ T.root.times) (d : Dest D) :
    (∑ i ∈ active T.rounded (rest X D) t, charge T a x d i) +
      Box.Availability.load Y (fun b => if f b = d then Y.height b / scale D H else 0) t ≤
      budget ((number D).symm d) := by
  have hr := hg.ranked_budget t ht ((number D).symm d)
  have hb := hp.budget t ht (shared D d)
  simp only [(shared D).injective.eq_iff] at hb
  have ho : out D = d ↔ none = (number D).symm d := (number D).eq_symm_apply.symm
  simp only [ho] at hb
  apply (add_le_add le_rfl (hf.2 d t)).trans
  rw [← add_assoc,bill_split,bill_flexible hg hh]
  apply le_trans (add_le_add_left (bill_limit hp hx t d) _)
  have he := error_pos T.large
  refine le_trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 1+error D/16)) _) _) ?_
  exact total_le T.large _ hr

end DSA.Reduction
