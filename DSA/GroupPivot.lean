/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedProof

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

/-! For ranked times the horizon is short. Use a midpoint if the old
changes have total mass below τ. Otherwise cut where their prefix first
reaches 3τ/4. The next cut along either branch must be a midpoint. -/

def span (a b : ℚ) (t : ℚ) := a ≤ t ∧ t < b

noncomputable def motion (X : Instance ι) (D : ℚ → Prop) (A : Finset ι) :=
  ∑ i ∈ changing X A D, X.height i

def Crosses (X : Instance ι) (A : Finset ι) (event : ι → ℚ) (c m : ℚ) : Prop :=
  c ≤ massAt X A event m ∧ ∀ t < m, massAt X A event t < c

theorem crossing {event : ι → ℚ} (ht : 0 < τ) (hm : τ ≤ ∑ i ∈ A, X.height i) :
    ∃ i ∈ A, Crosses X A event τ (event i) := by
  have ha : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hm
    exact ht.not_ge hm
  obtain ⟨j,hj,hmax⟩ := exists_max_image A event ha
  have hj' : through A event (event j) = A := filter_true_of_mem hmax
  let B := A.filter fun i => τ ≤ massAt X A event (event i)
  have he : B.Nonempty := ⟨j,mem_filter.mpr ⟨hj,by rwa [massAt,hj']⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image B event he
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  refine ⟨i,hi',hi'',fun t hti => lt_of_not_ge fun h => ?_⟩
  have ht' : (through A event t).Nonempty := by
    by_contra hn
    rw [massAt,not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    exact ht.not_ge h
  obtain ⟨r,hr,hmax'⟩ := exists_max_image _ event ht'
  obtain ⟨hra,hrt⟩ := mem_filter.mp hr
  have heq : through A event (event r) = through A event t :=
    Subset.antisymm (through_mono _ _ hrt)
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,hmax' p hp⟩)
  have hr' : r ∈ B := mem_filter.mpr ⟨hra,by rwa [massAt,heq]⟩
  exact hti.not_ge ((hmin r hr').trans hrt)

def Cut (X : Instance ι) (A : Finset ι) (a b τ m : ℚ) :=
  a < m ∧ m < b ∧
  if motion X (span a b) A < τ then m = (a+b)/2
  else Crosses X (changing X A (span a b)) (boundary X (span a b)) (3*τ/4) m

theorem choose_cut (h : Valid X (span a b) A τ k f) (ht : 0 < τ) (hab : a < b) :
    ∃ m, Cut X A a b τ m := by
  by_cases hv : motion X (span a b) A < τ
  · exact ⟨(a+b)/2,by linarith,by linarith,by rw [ite_eq_left hv]⟩
  have hw : 3*τ/4 ≤ motion X (span a b) A := by linarith
  obtain ⟨i,hi,hcross⟩ := crossing (event := boundary X (span a b)) (by linarith) hw
  obtain ⟨⟨s,hs,hs'⟩,⟨t,ht,ht'⟩⟩ := h.external.straddles (fun _ z => z) hi
  exact ⟨_,hs.1.trans_lt hs',ht'.trans_lt ht.2,by rw [ite_eq_right hv]; exact hcross⟩

theorem Cut.remaining (h : Valid X (span a b) A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hc : Cut X A a b τ m) (he : Child (span a b) {m} E) :
    motion X E A < τ ∧ (τ ≤ motion X (span a b) A → motion X E A ≤ 3*τ/4) := by
  classical
  have hh := hc.2.2
  split at hh
  · rename_i hv
    have hu : motion X E A ≤ motion X (span a b) A :=
      sum_le_sum_of_subset_of_nonneg (changing_mono X A he.subset) (fun i _ _ => (X.pos i).le)
    exact ⟨hu.trans_lt hv,fun h => False.elim (hv.not_ge h)⟩
  suffices hh' : motion X E A ≤ 3*τ/4 from ⟨by linarith,fun _ => hh'⟩
  let C := changing X A (span a b)
  let e := boundary X (span a b)
  by_cases hx : ∃ t, E t ∧ m ≤ t
  · obtain ⟨t,het,hmt⟩ := hx
    have inc : changing X A E ⊆ C \ through C e m := by
      intro i hi
      obtain ⟨s,hs,hs'⟩ := (h.external.straddles he.subset hi).1
      have hmi : m < e i := (he.same s t hs het _ (mem_singleton_self m) hmt).trans_lt hs'
      exact mem_sdiff.mpr ⟨changing_mono X A he.subset hi,fun hm => hmi.not_ge (mem_filter.mp hm).2⟩
    apply (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => (X.pos i).le)).trans
    rw [sum_sdiff_eq_sub (show through C e m ⊆ C from filter_subset _ _)]
    have hb : ∑ i ∈ C, X.height i ≤ τ+7*τ^2 := h.varies
    have hlo : 3*τ/4 ≤ ∑ i ∈ through C e m, X.height i := hh.1
    nlinarith
  · by_cases hn : (changing X A E).Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image _ e hn
      obtain ⟨t,het,hjt⟩ := (h.external.straddles he.subset hj).2
      have hjm : e j < m := hjt.trans_lt (lt_of_not_ge (fun z => hx ⟨t,het,z⟩))
      apply le_trans _ (hh.2 _ hjm).le
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_filter.mpr ⟨changing_mono X A he.subset hi,hmax _ hi⟩)
        (fun i _ _ => (X.pos i).le)
    · rw [motion,not_nonempty_iff_eq_empty.mp hn,sum_empty]
      positivity

end DSA.RAM.Grouping
