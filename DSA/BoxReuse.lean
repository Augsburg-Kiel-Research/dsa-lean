/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxChanges

@[expose] public section

/-!
# One complete auxiliary allocation step

A child can reuse every box of the parent at its original capacity. For
the extension, the minimum of the box capacity and the total height touching
the call is a sufficient upper bound on the inherited occupation of a box.
-/

namespace DSA.Box.Auxiliary

open Finset

variable {ι : Type} (X : Instance ι) (D : ℚ → Prop) (A : Finset ι)

noncomputable def persistent : Finset ι := by
  classical
  exact A.filter fun i => ∀ t, D t → X.Active i t

/-- Count a label at most once in an inherited box in this call. -/
noncomputable def reserve (τ : ℚ) (k : ℕ) (f : ι → ℕ) (j : ℕ) :=
  if j < k then min (τ^18) (added X.height (touching X A D) f j) else 0

structure Valid (τ : ℚ) (k : ℕ) (f : ι → ℕ) : Prop where
  external : External X A D
  varies : ∑ i ∈ changing X A D, X.height i ≤ τ + 7*τ^2
  bound : ∀ i ∈ A, f i < k
  capacity : ∀ j < k, ∀ t, D t → added X.height (here X A t) f j ≤ τ^18

variable {X D A} {S : Finset ι} {τ : ℚ} {k : ℕ} {f : ι → ℕ}

theorem mem_persistent {i : ι} :
    i ∈ persistent X D A ↔ i ∈ A ∧ ∀ t, D t → X.Active i t := by
  classical
  exact mem_filter

theorem persist_le [Fintype ι] (hpeak : X.peak ≤ 1) (A : Finset ι) {t : ℚ} (ht : D t) :
    ∑ i ∈ persistent X D A, X.height i ≤ 1 := by
  apply le_trans _ ((X.load_le_peak t).trans hpeak)
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hi => X.mem_live.mpr ((mem_persistent.mp hi).2 t ht)) (fun i _ _ => (X.pos i).le)

theorem Valid.total (h : Valid X D A τ k f) :
    ∑ j ∈ range k, reserve X D A τ k f j ≤
      (∑ i ∈ persistent X D A, X.height i) + τ + 7*τ^2 := by
  classical
  have hc : ∑ j ∈ range k, reserve X D A τ k f j ≤
      ∑ j ∈ range k, added X.height (touching X A D) f j := by
    apply sum_le_sum
    intro j hj
    rw [reserve, ite_eq_left (mem_range.mp hj)]
    exact min_le_right _ _
  rw [added_total (fun i hi => h.bound i (mem_touching.mp hi).1)] at hc
  let P := persistent X D A
  let V := changing X A D
  have inc : touching X A D ⊆ P ∪ V := by
    intro i hi
    by_cases h : ∀ t, D t → X.Active i t
    · exact mem_union_left _ (mem_persistent.mpr ⟨(mem_touching.mp hi).1,h⟩)
    · exact mem_union_right _ (mem_changing.mpr ⟨hi,h⟩)
  have he := sum_le_sum_of_subset_of_nonneg inc (f := X.height) (fun i _ _ => (X.pos i).le)
  have hn : 0 ≤ ∑ j ∈ P ∩ V, X.height j := sum_nonneg fun j _ => (X.pos j).le
  have hv : ∑ i ∈ V, X.height i ≤ τ + 7*τ^2 := h.varies
  change _ ≤ (∑ i ∈ P, X.height i) + _ + _
  linarith [sum_union_inter (s₁ := P) (s₂ := V) (f := X.height)]

theorem added_mono (X : Instance ι) (h : A ⊆ S) (f : ι → ℕ) (j : ℕ) :
    added X.height A f j ≤ added X.height S f j := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  split <;> first | exact (X.pos i).le | exact le_rfl

theorem Valid.inherited (h : Valid X D A τ k f) (j : ℕ) {t : ℚ} (ht : D t) :
    added X.height (here X A t) f j ≤ reserve X D A τ k f j := by
  rw [reserve]
  split
  · rename_i hj
    exact le_min (h.capacity j hj t ht) (added_mono X (fun i hi =>
      mem_touching.mpr ⟨(mem_filter.mp hi).1,t,ht,(mem_filter.mp hi).2⟩) _ _)
  · rename_i hj
    have hz : added X.height (here X A t) f j = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (ne_of_lt ((h.bound i (mem_filter.mp hi).1).trans_le (le_of_not_gt hj)))
    exact hz.le

variable [DecidableEq ι]

theorem Valid.insert [Fintype ι] (h : Valid X D A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hd : ∃ t, D t) (hpeak : X.peak ≤ 1) (hdis : Disjoint A S)
    (hh : ∀ i ∈ S, X.height i ≤ τ^40) (hr : ∑ i ∈ S, X.height i ≤ 7*τ^2) :
    ∃ n g, k ≤ n ∧ n ≤ k + S.card ∧
      (∀ i ∈ A, g i = f i) ∧ (∀ i ∈ A ∪ S, g i < n) ∧
      (∀ j < n, ∀ t, D t → added X.height (here X (A ∪ S) t) g j ≤ τ^18) ∧
      (k < n → (n : ℚ)*τ^18 ≤ (∑ i ∈ persistent X D A, X.height i) + 3*τ) := by
  have hsmall : τ^40 ≤ τ^18 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  have hold (j : ℕ) (hj : j < k) : reserve X D A τ k f j ≤ τ^18 := by
    rw [reserve,ite_eq_left hj]
    exact min_le_left _ _
  have hz (j : ℕ) (hj : k ≤ j) : reserve X D A τ k f j = 0 := by simp [reserve,hj.not_gt]
  obtain ⟨n,r,he⟩ := extend hold hz hsmall (fun i hi => ⟨(X.pos i).le,hh i hi⟩)
  let g := fun i => if i ∈ A then f i else r i
  have old (i : ι) (hi : i ∈ A) : g i = f i := ite_eq_left hi
  have new (i : ι) (hi : i ∈ S) : g i = r i :=
    ite_eq_right (fun ha => disjoint_left.mp hdis ha hi)
  obtain ⟨u,hu⟩ := hd
  refine ⟨n,g,he.grows,he.count,old,?_,?_,
    he.price ht h1 (persist_le hpeak A hu) h.total hr⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · rw [old i hi]
      exact (h.bound i hi).trans_le he.grows
    · rw [new i hi]
      exact he.bound i hi
  · intro j hj t hd
    have h₁ : added X.height (here X A t) g j = added X.height (here X A t) f j := by
      apply sum_congr rfl
      intro i hi
      rw [old i (mem_filter.mp hi).1]
    have h₂ : added X.height S g j = added X.height S r j := by
      apply sum_congr rfl
      intro i hi
      rw [new i hi]
    have heq : added X.height (here X (A ∪ S) t) g j =
        added X.height (here X A t) g j + added X.height (here X S t) g j := by
      unfold here added
      rw [filter_union,sum_union (hdis.mono (filter_subset _ _) (filter_subset _ _))]
    rw [heq,h₁]
    apply le_trans _ (he.fits j hj)
    exact add_le_add (h.inherited j hd) ((added_mono X (filter_subset _ _) g j).trans_eq h₂)

/-- For a child, each marked point is on the same side of all its slots. -/
structure Child (D : ℚ → Prop) (M : Finset ℚ) (E : ℚ → Prop) : Prop where
  subset : ∀ t, E t → D t
  same : ∀ s t, E s → E t → ∀ m ∈ M, m ≤ t → m ≤ s

theorem Valid.step [Fintype ι] (h : Valid X D A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hd : ∃ t, D t) (hpeak : X.peak ≤ 1) (hdis : Disjoint A S)
    (hh : ∀ i ∈ S, X.height i ≤ τ^40) (hr : ∑ i ∈ S, X.height i ≤ 7*τ^2)
    {M : Finset ℚ} (hm : changeMarks X A D τ ⊆ M)
    (hit : ∀ i ∈ S, ∃ m ∈ M, X.Active i m) :
    ∃ n g, k ≤ n ∧ n ≤ k + S.card ∧
      (∀ i ∈ A, g i = f i) ∧ (∀ i ∈ A ∪ S, g i < n) ∧
      (∀ j < n, ∀ t, D t → added X.height (here X (A ∪ S) t) g j ≤ τ^18) ∧
      (k < n → (n : ℚ)*τ^18 ≤ (∑ i ∈ persistent X D A, X.height i) + 3*τ) ∧
      ∀ E, Child D M E → Valid X E (A ∪ S) τ n g := by
  obtain ⟨n,g,hk,hn,hold,hb,hcap,hprice⟩ := h.insert ht h1 hd hpeak hdis hh hr
  refine ⟨n,g,hk,hn,hold,hb,hcap,hprice,fun E he =>
    ⟨?_,?_,hb,fun j hj t het => hcap j hj t (he.subset t het)⟩⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (h.external i hi).imp (fun hl t hte => hl t (he.subset t hte))
        (fun hr t hte => hr t (he.subset t hte))
    · obtain ⟨m,hm,ha⟩ := hit i hi
      by_cases hl : ∃ t, E t ∧ m ≤ t
      · obtain ⟨t,het,hmt⟩ := hl
        exact Or.inl (fun u heu => ha.1.trans (he.same u t heu het m hm hmt))
      · exact Or.inr (fun t het => (lt_of_not_ge (fun h => hl ⟨t,het,h⟩)).trans ha.2)
  · have hvar := h.external.variation he.subset ht
      (fun s t hs ht m hmem => he.same s t hs ht m (hm hmem))
    let P := changing X A E
    have inc : changing X (A ∪ S) E ⊆ P ∪ S := by
      intro i hi
      obtain ⟨hi,hvar⟩ := mem_changing.mp hi
      obtain ⟨hi,hits⟩ := mem_touching.mp hi
      exact mem_union.mpr ((mem_union.mp hi).imp_left
        (fun ih => mem_changing.mpr ⟨mem_touching.mpr ⟨ih,hits⟩,hvar⟩))
    have hd' : Disjoint P S :=
      hdis.mono_left (fun _ hi => (mem_touching.mp (mem_changing.mp hi).1).1)
    apply le_trans (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => (X.pos i).le))
    rw [sum_union hd']
    exact add_le_add hvar.le hr

omit [DecidableEq ι] in
theorem root_valid (X : Instance ι) (D : ℚ → Prop) (ht : 0 < τ) :
    Valid X D ∅ τ 0 (fun _ => 0) := by
  refine ⟨by simp [External], ?_, by simp, by simp⟩
  simp only [changing,touching,filter_empty,sum_empty]
  positivity

end DSA.Box.Auxiliary
