/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxTree

@[expose] public section

/-!
# Weighted cohorts, prior to destination assignment

A partition certificate records exactly which labels become residual.
Each leaf of the certificate is one common-slot cohort, with weighted
ranks for both orders. Internal nodes combine disjoint families.
-/

namespace DSA.Box.Auxiliary

open Finset

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (τ : ℚ)

inductive Cohorts : Finset ι → Finset ι → Prop
  | empty : Cohorts ∅ ∅
  | single {J : Finset ι} (r : Ranks X J) (m : ℚ) (hc : ∀ i ∈ J, X.Active i m) :
      Cohorts J (r.residual (τ^3))
  | join {J K S T : Finset ι} (h : Disjoint J K) (l : Cohorts J S) (r : Cohorts K T) :
      Cohorts (J ∪ K) (S ∪ T)

variable {X τ} {J K S T A : Finset ι} {D E F : ℚ → Prop} {k : ℕ} {f : ι → ℕ}

theorem Cohorts.subset (h : Cohorts X τ J S) : S ⊆ J := by
  induction h with
  | empty => exact Subset.refl _
  | single => exact filter_subset _ _
  | join _ _ _ hl hr => exact union_subset_union hl hr

theorem weighted_cohorts (ht : 0 < τ) (M : Finset ℚ)
    (hh : ∀ i ∈ J, X.height i ≤ τ^40) (hhit : ∀ i ∈ J, ∃ t ∈ M, X.Active i t) :
    ∃ S, Cohorts X τ J S ∧ ∑ i ∈ S, X.height i ≤ (M.card : ℚ) * (2*(τ^3+τ^40)) := by
  induction M using Finset.induction_on generalizing J with
  | empty =>
    have he : J = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨_,h,_⟩ := hhit i hi
      contradiction
    rw [he]
    exact ⟨∅,Cohorts.empty,by simp⟩
  | @insert m M hm ih =>
    let yes := here X J m
    let no := J \ yes
    have hy : yes ⊆ J := filter_subset _ _
    have hit (i : ι) (hi : i ∈ no) : ∃ t ∈ M, X.Active i t := by
      obtain ⟨hiJ,hne⟩ := mem_sdiff.mp hi
      obtain ⟨t,ht,ha⟩ := hhit i hiJ
      rcases mem_insert.mp ht with rfl | ht
      · exact False.elim (hne (mem_filter.mpr ⟨hiJ,ha⟩))
      · exact ⟨t,ht,ha⟩
    obtain ⟨S,hS,hb⟩ := ih (fun i hi => hh i (mem_sdiff.mp hi).1) hit
    obtain ⟨r⟩ := ranks_exist X yes
    have hC : Cohorts X τ yes (r.residual (τ^3)) :=
      Cohorts.single r m (fun i hi => (mem_filter.mp hi).2)
    have hR := r.residual_le (show 0 ≤ τ^3 by positivity)
      (show 0 ≤ τ^40 by positivity) (fun i hi => hh i (hy hi))
    have hd : Disjoint yes no := disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)
    have hc := Cohorts.join hd hC hS
    rw [show yes ∪ no = J from union_sdiff_of_subset hy] at hc
    refine ⟨_,hc,?_⟩
    rw [sum_union (hd.mono hC.subset hS.subset),card_insert_of_notMem hm,Nat.cast_succ]
    linarith

def Distributed (X : Instance ι) (τ : ℚ) (D : ℚ → Prop) (A : Finset ι)
    (k : ℕ) (f : ι → ℕ) (J : Finset ι) : Prop :=
  ∃ S, Cohorts X τ J S ∧ ∃ r n, Fragment X τ D A k f (A ∪ S) r n

theorem Distributed.empty (hb : ∀ i ∈ A, f i < k)
    (hc : ∀ j < k, ∀ t, D t → added X.height (here X A t) f j ≤ τ^18) :
    Distributed X τ D A k f ∅ := by
  exact ⟨∅,Cohorts.empty,f,fun _ => k,by rw [union_empty]; exact Fragment.empty hb hc⟩

theorem Distributed.join (hl : Distributed X τ E A k f J) (hr : Distributed X τ F A k f K)
    (hd : Disjoint J K) (hb : ∀ i ∈ A, f i < k)
    (cover : ∀ t, D t ↔ E t ∨ F t) (dis : ∀ t, E t → ¬ F t) :
    Distributed X τ D A k f (J ∪ K) := by
  obtain ⟨S,hS,r,n,h⟩ := hl
  obtain ⟨T,hT,v,m,h'⟩ := hr
  obtain ⟨r',n',hfrag⟩ := h.join h' hb cover dis
  have he : A ∪ S ∪ (A ∪ T) = A ∪ (S ∪ T) := by ext i; simp only [mem_union]; tauto
  rw [he] at hfrag
  exact ⟨_,Cohorts.join hd hS hT,r',n',hfrag⟩

theorem Distributed.prepend {l : ℕ} {g : ι → ℕ}
    (h : Distributed X τ D (A ∪ S) l g K) (hj : Cohorts X τ J S)
    (ht : 0 < τ) (hdis : Disjoint J K) (hprior : ∀ i ∈ A, g i = f i)
    (hscope : ∀ i ∈ J, ∀ t, X.Active i t → D t)
    (hk : k ≤ l) (hp : k < l → (l : ℚ)*τ^18 ≤
      (∑ i ∈ persistent X D A, X.height i) + 3*τ) :
    Distributed X τ D A k f (J ∪ K) := by
  obtain ⟨T,hT,r,n,h'⟩ := h
  have hf := h'.prepend ht subset_union_left hprior
    (fun i hi hn => hscope _ (hj.subset ((mem_union.mp hi).resolve_left hn))) hk hp
  rw [union_assoc] at hf
  exact ⟨_,Cohorts.join hdis hj hT,r,n,hf⟩

end DSA.Box.Auxiliary
