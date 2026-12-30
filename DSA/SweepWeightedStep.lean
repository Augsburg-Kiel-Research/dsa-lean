/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedExtend

@[expose] public section

/-!
# Preserving the computed row numbers

These forms of the insertion and joining lemmas retain agreement with
the child tables. The reconstruction needs those particular row numbers.
-/
namespace DSA.Machine.Tiny

open DSA.Box DSA.Box.Auxiliary DSA.Box.Algorithm DSA.Box.Availability Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ} {D E F : ℚ → Prop}
    {A S T U : Finset ι} {f g r v : ι → ℕ} {k l : ℕ} {M : Finset ℚ}

structure Applied (X : Instance ι) (D : ℚ → Prop) (A S : Finset ι) (τ : ℚ)
    (k : ℕ) (f : ι → ℕ) (M : Finset ℚ) (l : ℕ) (g : ι → ℕ) : Prop where
  grows : k ≤ l
  old : ∀ i ∈ A, g i = f i
  bound : ∀ i ∈ A ∪ S, g i < l
  capacity : ∀ j < l, ∀ t, D t → added X.height (here X (A ∪ S) t) g j ≤ τ^18
  price : k < l → (l : ℚ)*τ^18 ≤ (∑ i ∈ persistent X D A, X.height i) + 3*τ
  child : ∀ E, Child D M E → Valid X E (A ∪ S) τ l g

theorem inserted_with_variation [Fintype ι] (h : Valid X D A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hd : ∃ t, D t) (hpeak : X.peak ≤ 1) (hdis : Disjoint A S)
    (hr : ∑ i ∈ S, X.height i ≤ 7*τ^2)
    (hv : ∀ E, Child D M E → ∑ i ∈ changing X A E, X.height i < τ)
    (hit : ∀ i ∈ S, ∃ m ∈ M, X.Active i m)
    (he : Extension X.height S (reserve X D A τ k f) k (τ^18) (τ^40) l r) :
    ∃ g, Applied X D A S τ k f M l g ∧ (∀ i ∈ S, g i = r i) ∧ (∀ i ∉ A, g i = r i) := by
  let g := fun i => if i ∈ A then f i else r i
  have old (i : ι) (hi : i ∈ A) : g i = f i := ite_eq_left hi
  have new (i : ι) (hi : i ∈ S) : g i = r i :=
    ite_eq_right (fun ha => disjoint_left.mp hdis ha hi)
  obtain ⟨u,hu⟩ := hd
  have hb (i : ι) (hi : i ∈ A ∪ S) : g i < l := by
    rcases mem_union.mp hi with hi | hi
    · rw [old i hi]
      exact (h.bound i hi).trans_le he.grows
    · rw [new i hi]
      exact he.bound i hi
  have hcap (j : ℕ) (hj : j < l) (t : ℚ) (hd : D t) :
      added X.height (here X (A ∪ S) t) g j ≤ τ^18 := by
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

  refine ⟨g,⟨he.grows,old,hb,hcap,he.price ht h1 (persist_le hpeak A hu) h.total hr,
    fun E he => ⟨?_,?_,hb,fun j hj t het => hcap j hj t (he.subset t het)⟩⟩,new,fun _ hi => ite_eq_right hi⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (h.external i hi).imp (fun hl t hte => hl t (he.subset t hte))
        (fun hr t hte => hr t (he.subset t hte))
    · obtain ⟨m,hm,ha⟩ := hit i hi
      by_cases hl : ∃ t, E t ∧ m ≤ t
      · obtain ⟨t,het,hmt⟩ := hl
        exact Or.inl (fun u heu => ha.1.trans (he.same u t heu het m hm hmt))
      · exact Or.inr (fun t het => (lt_of_not_ge (fun h => hl ⟨t,het,h⟩)).trans ha.2)
  · have hvar := hv E he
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

theorem inserted_step [Fintype ι] (h : Valid X D A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hd : ∃ t, D t) (hpeak : X.peak ≤ 1) (hdis : Disjoint A S)
    (hr : ∑ i ∈ S, X.height i ≤ 7*τ^2) (hm : changeMarks X A D τ ⊆ M)
    (hit : ∀ i ∈ S, ∃ m ∈ M, X.Active i m)
    (he : Extension X.height S (reserve X D A τ k f) k (τ^18) (τ^40) l r) :
    ∃ g, Applied X D A S τ k f M l g ∧ ∀ i ∈ S, g i = r i := by
  obtain ⟨g,hg,hnew,_⟩ := inserted_with_variation h ht h1 hd hpeak hdis hr
    (fun E hc => h.external.variation hc.subset ht
      (fun s t hs hte m hmem => hc.same s t hs hte m (hm hmem))) hit he
  exact ⟨g,hg,hnew⟩

omit [DecidableEq ι] in
theorem restrict_valid (h : Valid X D A τ k f) (hs : ∀ t, E t → D t) :
    Valid X E A τ k f := by
  refine ⟨fun i hi => (h.external i hi).imp (fun hf t ht => hf t (hs t ht))
    (fun hf t ht => hf t (hs t ht)),?_,h.bound,
    fun j hj t ht => h.capacity j hj t (hs t ht)⟩
  exact (sum_le_sum_of_subset_of_nonneg (changing_mono X A hs) (fun i _ _ => (X.pos i).le)).trans
    h.varies

variable {n m : ℚ → ℕ}

theorem join_rows (hE : Fragment X τ E A k f T r n)
    (hF : Fragment X τ F A k f U v m)
    (hb : ∀ i ∈ A, f i < k) (cover : ∀ t, D t ↔ E t ∨ F t) (dis : ∀ t, E t → ¬ F t) :
    ∃ r' n', (∀ i ∈ T, r' i = r i) ∧ (∀ i ∈ U, r' i = v i) ∧
       Fragment X τ D A k f (T ∪ U) r' n' := by
  classical
  let row := fun i => if i ∈ T then r i else v i
  let count := fun t => if E t then n t else m t
  have he (t : ℚ) (ht : E t) : D t := (cover t).mpr (Or.inl ht)
  have hf (t : ℚ) (ht : F t) : D t := (cover t).mpr (Or.inr ht)
  have hr (i : ι) (hi : i ∈ T) : row i = r i := ite_eq_left hi
  have hv (i : ι) (hi : i ∈ U) : row i = v i := by
    by_cases h : i ∈ T
    · have ha : i ∈ A := by
        by_contra hn
        exact dis (X.start i) (hE.scope i h hn _ (X.active_start i))
          (hF.scope i hi hn _ (X.active_start i))
      exact (hr i h).trans ((hE.agrees _ ha).trans (hF.agrees _ ha).symm)
    · exact ite_eq_right h
  have hleft (t : ℚ) (ht : E t) : here X (T ∪ U) t = here X T t :=
    here_union hE.subset hF.scope (dis t ht)
  have hright (t : ℚ) (ht : F t) : here X (T ∪ U) t = here X U t := by
    rw [union_comm]
    exact here_union hF.subset hE.scope (fun h => dis t h ht)
  have hT (t : ℚ) (ht : E t) (i : ι) (hi : i ∈ T ∪ U) (ha : X.Active i t) : i ∈ T :=
    (mem_filter.mp ((hleft t ht) ▸ (show i ∈ here X (T ∪ U) t from mem_filter.mpr ⟨hi,ha⟩))).1
  have hU (t : ℚ) (ht : F t) (i : ι) (hi : i ∈ T ∪ U) (ha : X.Active i t) : i ∈ U :=
    (mem_filter.mp ((hright t ht) ▸ (show i ∈ here X (T ∪ U) t from mem_filter.mpr ⟨hi,ha⟩))).1
  have nr (t : ℚ) (ht : E t) : count t = n t := ite_eq_left ht
  have nv (t : ℚ) (ht : F t) : count t = m t := ite_eq_right (fun h => dis t h ht)
  refine ⟨row,count,hr,hv,⟨hE.subset.trans subset_union_left,
    fun i hi => (hr i (hE.subset hi)).trans (hE.agrees _ hi),?_,?_,?_,?_,?_⟩⟩
  · intro i hi hn t ht
    rcases mem_union.mp hi with hi | hi
    · exact he t (hE.scope i hi hn _ ht)
    · exact hf t (hF.scope i hi hn _ ht)
  · intro t ht
    rcases (cover t).mp ht with ht | ht
    · exact (hE.grows t ht).trans_eq (nr t ht).symm
    · exact (hF.grows t ht).trans_eq (nv t ht).symm
  · intro i hi t ht ha
    rcases (cover t).mp ht with ht | ht
    · have hi' := hT t ht i hi ha
      rw [hr i hi',nr t ht]
      exact hE.holds i hi' t ht ha
    · have hi' := hU t ht i hi ha
      rw [hv i hi',nv t ht]
      exact hF.holds i hi' t ht ha
  · intro t ht j hj
    rcases (cover t).mp ht with ht | ht
    · rw [nr t ht] at hj
      rw [change_here (r := row) (u := r) (hleft t ht) (by
        rw [hleft t ht]; exact fun i hi => hr i (mem_filter.mp hi).1)]
      exact hE.bound _ ht _ hj
    · rw [nv t ht] at hj
      rw [change_here (r := row) (u := v) (hright t ht) (by
        rw [hright t ht]; exact fun i hi => hv i (mem_filter.mp hi).1)]
      exact hF.bound _ ht _ hj
  · intro δ _ _ L a o W ha ho hw
    obtain ⟨P,hP,hP',hPs⟩ := hE.pay ha ho (hw.restrict ha he (Subset.refl _))
    obtain ⟨Q,hQ,hQ',hQs⟩ := hF.pay ha ho (hw.restrict ha hf (Subset.refl _))
    let V := fun t => if E t then P t else Q t
    have vp (t : ℚ) (ht : E t) : V t = P t := ite_eq_left ht
    have vq (t : ℚ) (ht : F t) : V t = Q t := ite_eq_right (fun h => dis t h ht)
    have agree (t : ℚ) (ht : D t) (j : ℕ) (hj : j < k) : V t j = W j := by
      rcases (cover t).mp ht with ht | ht
      · rw [vp t ht]; exact hP' t ht j hj
      · rw [vq t ht]; exact hQ' t ht j hj
    refine ⟨V,?_,agree,?_⟩
    · intro t ht
      rcases (cover t).mp ht with ht | ht
      · rw [vp t ht,nr t ht]
        exact (hP t ht).restrict ha (fun _ h => h) subset_union_left
      · rw [vq t ht,nv t ht]
        exact (hQ t ht).restrict ha (fun _ h => h) subset_union_right
    · intro i hi s t hs ht his hit
      by_cases h : i ∈ A
      · have hk' : row i < k := by
          rw [hr i (hE.subset h),hE.agrees i h]
          exact hb i h
        exact (agree s hs _ hk').trans (agree t ht _ hk').symm
      rcases mem_union.mp hi with hi | hi
      · have h₁ := hE.scope i hi h _ his
        have h₂ := hE.scope i hi h _ hit
        rw [vp s h₁,vp t h₂,hr i hi]
        exact hPs _ hi _ _ h₁ h₂ his hit
      · have h₁ := hF.scope i hi h _ his
        have h₂ := hF.scope i hi h _ hit
        rw [vq s h₁,vq t h₂,hv i hi]
        exact hQs _ hi _ _ h₁ h₂ his hit

end DSA.Machine.Tiny
