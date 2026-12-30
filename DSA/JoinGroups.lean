/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTapeTransfer

@[expose] public section

/-!
# Joining equal lifetimes

The map from the old labels to the new labels includes the singletons.
Its fibers are exactly the groups. Only groups that actually change a
height are subject to the given size bound.
-/

namespace DSA.Join
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {X : Instance ι} {Y : Instance κ} {f : ι → κ}

noncomputable def fiber (f : ι → κ) (j : κ) := univ.filter fun i => f i = j

@[simp] theorem mem_fiber {i : ι} {j : κ} : i ∈ fiber f j ↔ f i = j := by simp [fiber]

structure Formed (X : Instance ι) (Y : Instance κ) (f : ι → κ) : Prop where
  start : ∀ i, Y.start (f i) = X.start i
  stop : ∀ i, Y.stop (f i) = X.stop i
  mass : ∀ j, Y.height j = ∑ i ∈ fiber f j, X.height i

def Limited (X : Instance ι) (Y : Instance κ) (f : ι → κ) (s : ℚ) : Prop :=
  ∀ i, X.height i = Y.height (f i) ∨ Y.height (f i) ≤ s

noncomputable def opt (X : Instance ι) : ℝ := Classical.choose X.exists_optimal

theorem opt_feasible (X : Instance ι) : X.Feasible (opt X) := by
  obtain ⟨y,h⟩ := Classical.choose_spec X.exists_optimal
  exact ⟨_,h.1⟩

theorem opt_le {C : ℝ} (h : X.Feasible C) : opt X ≤ C := by
  obtain ⟨y,h'⟩ := Classical.choose_spec X.exists_optimal
  exact h'.2 C h

theorem peak_le_opt (X : Instance ι) : (X.peak : ℝ) ≤ opt X := by
  obtain ⟨_,h⟩ := opt_feasible X
  exact h.peak_le

omit [Fintype ι] in
theorem restore {u : ℚ} (hu : 0 < u) {offset : ι → ℚ} (e : Sweep.Expansion X Y u f offset)
    {C : ℝ} (h : Y.Feasible C) : X.Feasible (↑u * C) := by
  obtain ⟨_,hy⟩ := h
  exact ⟨_,Reduction.insert_members e (Y.scale_fits hu hy)⟩

namespace Formed
variable (h : Formed X Y f)

include h

theorem active (i : ι) (t : ℚ) : Y.Active (f i) t ↔ X.Active i t := by
  simp [Instance.Active,h.start,h.stop]

theorem onto : Function.Surjective f := by
  intro j
  by_contra hn
  have he : fiber f j = ∅ := by ext i; simp [show f i ≠ j from fun he => hn ⟨i,he⟩]
  have := Y.pos j
  rw [h.mass,he,sum_empty] at this
  exact lt_irrefl _ this

theorem scale {q : ℚ} (hq : 0 < q) :
    Formed (X.scale q hq) (Y.scale q hq) f := by
  refine ⟨h.start,h.stop,fun j => ?_⟩
  simp only [Instance.scale_height,h.mass,mul_sum]

theorem height_le (i : ι) : X.height i ≤ Y.height (f i) := by
  rw [h.mass]
  exact single_le_sum (f := X.height) (fun j _ => (X.pos j).le) (by simp)

theorem offsets : ∃ v, Sweep.Expansion X Y 1 f v := by
  let e := Fintype.equivFin ι
  let s := fun i => (fiber f (f i)).filter fun j => e j < e i
  let v := fun i => ∑ j ∈ s i, X.height j
  have step (i : ι) (t : Finset ι) (hi : i ∈ t) (hst : s i ⊆ t) :
      v i + X.height i ≤ ∑ j ∈ t, X.height j := by
    have hm := sum_le_sum_of_subset_of_nonneg (insert_subset hi hst)
      (fun j _ _ => (X.pos j).le)
    simpa [v,s,add_comm] using hm
  have before (i j : ι) (he : f i = f j) (hlt : e i < e j) : v i + X.height i ≤ v j := by
    refine step i (s j) (by simp [s,he,hlt]) ?_
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨he ▸ hk₁,hk₂.trans hlt⟩
  refine ⟨v,zero_le_one,fun i t => (h.active i t).mpr,?_,?_⟩
  · intro i
    rw [one_mul,h.mass]
    exact ⟨sum_nonneg (fun j _ => (X.pos j).le),step i _ (by simp) (filter_subset _ _)⟩
  · intro i j hn _ he
    exact (lt_or_gt_of_ne (e.injective.ne hn)).imp (before i j he) (before j i he.symm)

variable [Fintype κ]

theorem load (t : ℚ) : Y.load t = X.load t := by
  unfold Instance.load
  rw [← sum_fiberwise (X.live t) f X.height,Instance.live, sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : Y.Active j t
  · rw [ite_eq_left hj,h.mass]
    congr 1
    ext i
    simp only [mem_fiber,mem_filter,Instance.mem_live]
    exact ⟨fun hi => ⟨(h.active i t).mp (by rwa [hi]),hi⟩,And.right⟩
  · rw [ite_eq_right hj]
    symm
    apply sum_eq_zero
    intro i hi
    have hi' := mem_filter.mp hi
    exact (hj (hi'.2 ▸ (h.active i t).mpr (X.mem_live.mp hi'.1))).elim

theorem peak : Y.peak = X.peak := by
  apply le_antisymm
  · exact Y.peak_le fun t => (h.load t).trans_le (X.load_le_peak t)
  · exact X.peak_le fun t => (h.load t).symm.trans_le (Y.load_le_peak t)

theorem monotone : opt X ≤ opt Y := by
  obtain ⟨v,hv⟩ := h.offsets
  simpa using opt_le (restore zero_lt_one hv (opt_feasible Y))

end Formed
end DSA.Join
