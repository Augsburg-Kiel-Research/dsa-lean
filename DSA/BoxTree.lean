/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReceipts

@[expose] public section

/-!
# Composition of auxiliary allocation steps

The assignment to a row is constant during the life of each member.
It may be reused in disjoint gaps. This permits induction on the
remaining requests independently of the destination alphabet.
-/

namespace DSA.Box.Auxiliary

open Finset Availability

variable {ι : Type} (X : Instance ι) (τ : ℚ)

/-- A fragment of the recursive solution. T includes previously assigned
labels. The row numbers and the number of open rows precede the quantifier
over all choices of destinations and allowed sets. -/
structure Fragment (D : ℚ → Prop) (A : Finset ι) (k : ℕ) (f : ι → ℕ)
    (T : Finset ι) (r : ι → ℕ) (n : ℚ → ℕ) : Prop where
  subset : A ⊆ T
  agrees : ∀ i ∈ A, r i = f i
  scope : ∀ i ∈ T, i ∉ A → ∀ t, X.Active i t → D t
  grows : ∀ t, D t → k ≤ n t
  holds : ∀ i ∈ T, ∀ t, D t → X.Active i t → r i < n t
  bound : ∀ t, D t → ∀ j < n t, added X.height (here X T t) r j ≤ τ^18
  pay : ∀ {δ : Type} [Fintype δ] [DecidableEq δ] {L : δ → ℚ → Prop}
    {a : ι → δ → ℚ} {o : δ} {W : ℕ → δ → ℚ},
    Allocation X L a → (∀ t, L o t) → Settled X L a o τ D A k W →
    ∃ V : ℚ → ℕ → δ → ℚ,
      (∀ t, D t → Settled X L a o τ (fun u => u = t) T (n t) (V t)) ∧
      (∀ t, D t → ∀ j < k, V t j = W j) ∧
      (∀ i ∈ T, ∀ s t, D s → D t → X.Active i s → X.Active i t → V s (r i) = V t (r i))

variable {X τ} {D E F : ℚ → Prop} {A S T U : Finset ι}
    {k l : ℕ} {f g r v : ι → ℕ} {n m : ℚ → ℕ}

theorem Fragment.empty (hb : ∀ i ∈ A, f i < k)
    (hc : ∀ j < k, ∀ t, D t → added X.height (here X A t) f j ≤ τ^18) :
    Fragment X τ D A k f A f (fun _ => k) := by
  refine ⟨Subset.refl _,fun _ _ => rfl,fun _ hi hn => False.elim (hn hi),fun _ _ => le_rfl,
    fun i hi _ _ _ => hb i hi,fun t ht j hj => hc j hj t ht,?_⟩
  intro δ _ _ L a o W ha _ hw
  exact ⟨fun _ => W,fun t ht => hw.restrict ha (fun _ hu => hu.symm ▸ ht) (Subset.refl _),
    fun _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ => rfl⟩

theorem Fragment.prepend (h : Fragment X τ D S l g T r n)
    (ht : 0 < τ) (hs : A ⊆ S) (hprior : ∀ i ∈ A, g i = f i)
    (hscope : ∀ i ∈ S, i ∉ A → ∀ t, X.Active i t → D t)
    (hk : k ≤ l) (hp : k < l → (l : ℚ)*τ^18 ≤
      (∑ i ∈ persistent X D A, X.height i) + 3*τ) :
    Fragment X τ D A k f T r n := by
  refine ⟨hs.trans h.subset,fun i hi => (h.agrees _ (hs hi)).trans (hprior _ hi),
    ?_,fun t ht => hk.trans (h.grows _ ht),h.holds,h.bound,?_⟩
  · intro i hi hne
    by_cases hmem : i ∈ S
    · exact hscope i hmem hne
    · exact h.scope i hi hmem
  · intro δ _ _ L a o W ha ho hw
    obtain ⟨W',hw',he⟩ := hw.grow ha ho ht hk hp
    obtain ⟨V,hv,hv',hst⟩ := h.pay ha ho (hw'.restrict ha (fun _ h => h) hs)
    exact ⟨V,hv,fun t ht j hj => (hv' t ht j (hj.trans_le hk)).trans (he j hj),hst⟩

theorem change_here {u : ι → ℕ} {s : ℚ} (hs : here X T s = here X U s)
    (hv : ∀ i ∈ here X T s, r i = u i) (j : ℕ) :
    added X.height (here X T s) r j = added X.height (here X U s) u j := by
  rw [← hs]
  apply sum_congr rfl
  intro i hi
  rw [hv _ hi]

theorem here_union [DecidableEq ι] (hT : A ⊆ T)
    (hu : ∀ i ∈ U, i ∉ A → ∀ t, X.Active i t → F t)
    {t : ℚ} (ht : ¬ F t) : here X (T ∪ U) t = here X T t := by
  apply Subset.antisymm _ (here_mono subset_union_left _)
  intro i hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨?_,ha⟩
  rcases mem_union.mp hi with h | h
  · exact h
  · exact hT (by_contra (fun he => ht (hu i h he t ha)))

theorem Fragment.join [DecidableEq ι] (hE : Fragment X τ E A k f T r n)
    (hF : Fragment X τ F A k f U v m)
    (hb : ∀ i ∈ A, f i < k) (cover : ∀ t, D t ↔ E t ∨ F t) (dis : ∀ t, E t → ¬ F t) :
    ∃ r' n', Fragment X τ D A k f (T ∪ U) r' n' := by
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
  refine ⟨row,count,⟨hE.subset.trans subset_union_left,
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

end DSA.Box.Auxiliary
