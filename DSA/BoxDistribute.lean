/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxStages

@[expose] public section

/-!
# Weighted gap recursion

All choices of cohorts, rows, and opening times are made independently
of the destinations. Each nonempty step consumes a request containing
the progress mark. The recursive statement keeps an arbitrary inherited
assignment with the change invariant, so siblings can reuse it separately.
-/

namespace DSA.Box.Auxiliary

open Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ} {D : ℚ → Prop}
    {A J : Finset ι} {M : Finset ℚ} {k : ℕ} {f : ι → ℕ}

theorem gather (hb : ∀ i ∈ A, f i < k)
    (hc : ∀ j < k, ∀ t, D t → added X.height (here X A t) f j ≤ τ^18)
    (hin : ∀ i ∈ J, ∀ t, X.Active i t → D t)
    (hav : ∀ i ∈ J, ∀ m ∈ M, ¬ X.Active i m)
    (hsolve : ∀ E, Child D M E → ∀ S ⊆ J, (∀ i ∈ S, ∀ t, X.Active i t → E t) →
      Distributed X τ E A k f S) : Distributed X τ D A k f J := by
  classical
  induction J using Finset.strongInductionOn generalizing D with
  | _ J ih =>
    by_cases hn : J.Nonempty
    · obtain ⟨i,hi⟩ := hn
      let code := fun t => key M.toList t
      let z := code (X.start i)
      let E := fun t => D t ∧ code t = z
      let F := fun t => D t ∧ code t ≠ z
      let yes := J.filter (fun j => code (X.start j) = z)
      let no := J \ yes
      have hy : yes ⊆ J := filter_subset _ _
      have hno : no ⊆ J := sdiff_subset
      have hchild : Child D M E := by
        refine ⟨fun _ h => h.1,fun s t hs ht m hm hmt => ?_⟩
        exact (same_side (mem_toList.mpr hm) (ht.2.trans hs.2.symm)).mp hmt
      have hk (j : ι) (hj : j ∈ J) (t : ℚ) (ha : X.Active j t) :
          code t = code (X.start j) :=
        avoid_key (fun m hm => hav j hj m (mem_toList.mp hm)) ha
      have hyes := hsolve E hchild yes hy (fun j hj t ha =>
        ⟨hin j (hy hj) t ha,(hk j (hy hj) t ha).trans (mem_filter.mp hj).2⟩)
      have hlt : no ⊂ J := by
        apply (ssubset_iff_of_subset hno).mpr
        exact ⟨i,hi,fun h => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hi,rfl⟩)⟩
      have hno' : Distributed X τ F A k f no := by
        apply ih no hlt (D := F) (fun j hj t ht => hc _ hj _ ht.1) _
          (fun j hj => hav _ (hno hj))
        · intro U hu S hS
          exact hsolve U ⟨fun t ht => (hu.subset t ht).1,hu.same⟩ S (hS.trans hno)
        · intro j hj t ha
          refine ⟨hin _ (hno hj) _ ha,fun he => (mem_sdiff.mp hj).2 ?_⟩
          exact mem_filter.mpr ⟨hno hj,(hk j (hno hj) t ha).symm.trans he⟩
      have heq : yes ∪ no = J := union_sdiff_of_subset hy
      have hdis : Disjoint yes no := disjoint_left.mpr
        (fun _ h h' => (mem_sdiff.mp h').2 h)
      have hall : ∀ t, D t ↔ E t ∨ F t := by intro t; unfold E F; tauto
      rw [← heq]
      exact hyes.join hno' hdis hb hall (fun _ h h' => h'.2 h.2)
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact Distributed.empty hb hc

variable [Fintype ι]

theorem distribute (ht : 0 < τ) (h1 : τ ≤ 1/1000) (hpeak : X.peak ≤ 1)
    (h : Valid X D A τ k f) (hdis : Disjoint A J)
    (hh : ∀ i ∈ J, X.height i ≤ τ^40)
    (hin : ∀ i ∈ J, ∀ t, X.Active i t → D t) :
    Distributed X τ D A k f J := by
  classical
  induction J using Finset.strongInductionOn generalizing D A k f with
  | _ J ih =>
    by_cases hn : J.Nonempty
    · obtain ⟨i,hi⟩ := hn
      let u := X.start i
      let M := insert u (changeMarks X A D τ)
      let yes := J.filter (fun j => ∃ m ∈ M, X.Active j m)
      let no := J \ yes
      have hyes : yes ⊆ J := filter_subset _ _
      have hno : no ⊆ J := sdiff_subset
      have hhits (j : ι) (hj : j ∈ yes) : ∃ m ∈ M, X.Active j m := (mem_filter.mp hj).2
      have hdu : D u := hin i hi u (X.active_start i)
      have hlt : no ⊂ J := by
        apply (ssubset_iff_of_subset hno).mpr
        exact ⟨i,hi,fun h => (mem_sdiff.mp h).2 (mem_filter.mpr
          ⟨hi,u,mem_insert_self _ _,X.active_start i⟩)⟩
      have hτ : τ ≤ 1 := by linarith
      have hvar : (∑ j ∈ changing X A D, X.height j) ≤ 2 := by
        exact h.varies.trans (by nlinarith)
      have hm : (M.card : ℚ) ≤ 3/τ := changeMarks_card ht hτ u hvar
      obtain ⟨S,hS,hr⟩ := weighted_cohorts ht M (fun j hj => hh j (hyes hj)) hhits
      have hsub := hS.subset.trans hyes
      have hs : ∑ j ∈ S, X.height j ≤ 7*τ^2 :=
        hr.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans (residual_bound ht h1))
      obtain ⟨l,g,hk,_,hold,hb,hc,hprice,hchild⟩ :=
        h.step ht h1 ⟨u,hdu⟩ hpeak (hdis.mono_right hsub) (fun j hj => hh _ (hsub hj))
          hs (M := M) (subset_insert _ _) (fun j hj => hhits j (hS.subset hj))
      have hno' : Distributed X τ D (A ∪ S) l g no := by
        apply gather (M := M) hb hc (fun j hj => hin _ (hno hj))
        · intro j hj m hm ha
          exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hno hj,m,hm,ha⟩)
        · intro E he V hv hv'
          apply ih V (lt_of_le_of_lt hv hlt) (hchild E he) _
            (fun j hj => hh j (hno (hv hj))) hv'
          apply disjoint_left.mpr
          intro j hj hj'
          rcases mem_union.mp hj with hj | hj
          · exact disjoint_left.mp hdis hj (hno (hv hj'))
          · exact (mem_sdiff.mp (hv hj')).2 (hS.subset hj)
      have hd : Disjoint yes no := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
      have heq : yes ∪ no = J := union_sdiff_of_subset hyes
      rw [← heq]
      exact hno'.prepend hS ht hd hold (fun j hj => hin j (hyes hj)) hk hprice
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact Distributed.empty h.bound h.capacity

/-- Destination-independent recursive grouping of an arbitrary family of
tiny requests. The fragment provides the single assignment for each live
row and a pointwise guarantee at every time. -/
theorem weighted (ht : 0 < τ) (h1 : τ ≤ 1/1000) (hpeak : X.peak ≤ 1)
    (hh : ∀ i ∈ J, X.height i ≤ τ^40) :
    ∃ S, Cohorts X τ J S ∧ ∃ r n, Fragment X τ (fun _ => True) ∅ 0 (fun _ => 0) S r n := by
  obtain ⟨S,hS,r,n,hf⟩ := distribute ht h1 hpeak (root_valid X (fun _ => True) ht)
    (by simp) hh (by simp)
  exact ⟨S,hS,r,n,by simpa using hf⟩

end DSA.Box.Auxiliary
