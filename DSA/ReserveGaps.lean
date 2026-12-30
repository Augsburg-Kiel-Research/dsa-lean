/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveGrid

/-!
# Index immediately after a selected gap

The neighboring grids are indexed by 0 and D+1 here. Candidate j in
`Fin D` refers to grid j+1. A gap is a maximal interval of atoms outside
the cells occupied on the next finer grid. Of the two permanent neighbors,
only one is needed to show nesting. The strict comparison of widths at
successive grids prevents a finer selected gap from meeting this gap.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A K : Type*} [LinearOrder A] [Fintype A]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] {D : ℕ}

def interval (s : Finset A) :=
  ∀ ⦃x y z⦄, x ∈ s → z ∈ s → x ≤ y → y ≤ z → y ∈ s

/-- All indices here, including the parent of the coarsest grid and the
successor of the finest, are natural numbers. -/
structure Row (A : Type*) [LinearOrder A] where
  cell : ℕ → A → ℕ
  nested : ∀ ⦃i j⦄, i ≤ j → ∀ ⦃x y⦄, cell j x = cell j y → cell i x = cell i y
  convex : ∀ j ⦃x y z⦄, x ≤ y → y ≤ z → cell j x = cell j z → cell j x = cell j y
  earlier : A → Prop

namespace Row

variable (R : Row A)

def grid (D : ℕ) : Grid A D where
  cell j := R.cell (j.val + 1)
  nested _ _ h _ _ he := R.nested (Nat.succ_le_succ h) he

def occupied (i : ℕ) (x : A) :=
  ∃ y, R.earlier y ∧ R.cell i x = R.cell i y

omit [Fintype A] in
theorem occupied_coarse {i j : ℕ} (h : i ≤ j) {x : A} (hx : R.occupied j x) :
    R.occupied i x := by
  obtain ⟨y,hy,he⟩ := hx
  exact ⟨y,hy,R.nested h he⟩

omit [Fintype A] in
theorem occupied_whole {i : ℕ} {x y : A} (he : R.cell i x = R.cell i y)
    (hy : R.occupied i y) : R.occupied i x := by
  obtain ⟨z,hz,hzy⟩ := hy
  exact ⟨z,hz,he.trans hzy⟩

def free (i : ℕ) (s : Finset A) := ∀ x ∈ s, ¬ R.occupied i x

/-- A maximal interval of free atoms contains every free interval that
intersects it, including any free cell of the grid it meets. -/
structure Gap (i : ℕ) (s : Finset A) : Prop where
  nonempty : s.Nonempty
  convex : interval s
  free : R.free i s
  maximal : ∀ t, interval t → R.free i t → (∃ x, x ∈ s ∧ x ∈ t) → t ⊆ s

omit [Fintype A] in
theorem Gap.coarsen {R : Row A} {i j : ℕ} {s : Finset A}
    (h : R.Gap i s) (hij : i ≤ j) : R.free j s :=
  fun x hx hj => h.free x hx (R.occupied_coarse hij hj)

theorem Gap.whole {R : Row A} {i : ℕ} {s : Finset A}
    (h : R.Gap i s) {x y : A} (hx : x ∈ s) (he : R.cell i x = R.cell i y) :
    y ∈ s := by
  let c := univ.filter fun z => R.cell i x = R.cell i z
  have hc : interval c := by
    intro a b d ha hd hab hbd
    have e₁ := (mem_filter.mp ha).2
    have e₂ := (mem_filter.mp hd).2
    exact mem_filter.mpr ⟨mem_univ _,e₁.trans (R.convex i hab hbd (e₁.symm.trans e₂))⟩
  have hf : R.free i c :=
    fun z hz ho => h.free x hx (R.occupied_whole (mem_filter.mp hz).2 ho)
  have hn : ∃ z, z ∈ s ∧ z ∈ c := ⟨x,hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact h.maximal c hc hf hn (mem_filter.mpr ⟨mem_univ _,he⟩)

end Row

/-- Any choice of selected gaps with these local properties is sufficient. -/
structure Selection (R : Row A) (K : Type*) [Field K] [LinearOrder K] (D : ℕ) where
  width : A → K
  nonneg : ∀ x, 0 ≤ width x
  lower : Fin D → K
  upper : Fin D → K
  separate : ∀ i j, j.val = i.val + 1 → upper j < lower i
  selected : Fin D → Finset A → Prop
  gap : ∀ i s, selected i s → R.Gap (i.val+2) s
  limits : ∀ i s, selected i s →
    lower i ≤ (∑ x ∈ s, width x) ∧ (∑ x ∈ s, width x) ≤ upper i
  neighbor : ∀ i s, selected i s → ∃ y, R.occupied (i.val+2) y ∧
    ∀ x ∈ s, R.cell i.val x = R.cell i.val y

namespace Selection

variable {R : Row A} (B : Selection R K D)

def marked (i : Fin D) (x : A) :=
  R.occupied (i.val+1) x ∨
    ∃ s, B.selected i s ∧ ∃ y ∈ s, R.cell (i.val+1) x = R.cell (i.val+1) y

omit [IsStrictOrderedRing K] [Fintype A] in
theorem coarse {i : Fin D} {x : A} (h : B.marked i x) : R.occupied i.val x := by
  rcases h with ho | ⟨s,hs,y,hy,he⟩
  · exact R.occupied_coarse (by omega) ho
  obtain ⟨z,hz,hc⟩ := B.neighbor i s hs
  have he' := (R.nested (Nat.le_succ i.val) he).trans (hc y hy)
  exact R.occupied_whole he' (R.occupied_coarse (by omega) hz)

omit [IsStrictOrderedRing K] [Fintype A] in
theorem monotone {i j : Fin D} (h : i ≤ j) (x : A) (hx : B.marked j x) : B.marked i x := by
  rcases h.eq_or_lt with rfl | hlt
  · exact hx
  · exact Or.inl (R.occupied_coarse (Fin.lt_def.mp hlt) (B.coarse hx))

omit [IsStrictOrderedRing K] [Fintype A] in
theorem mark_whole {i : Fin D} {x y : A}
    (he : R.cell (i.val+1) x = R.cell (i.val+1) y) (hy : B.marked i y) :
    B.marked i x := by
  rcases hy with ho | ⟨s,hs,z,hz,hzy⟩
  · exact Or.inl (R.occupied_whole he ho)
  · exact Or.inr ⟨s,hs,z,hz,he.trans hzy⟩

noncomputable def mask : Mask (R.grid D) := by
  classical
  exact {
    covered := fun i x => decide (B.marked i x)
    nested := fun _ _ h x hx =>
      decide_eq_true (B.monotone h x (of_decide_eq_true hx))
    whole := by
      intro i x y he
      simp only [decide_eq_decide]
      exact ⟨B.mark_whole (i := i) he.symm,B.mark_whole (i := i) he⟩
  }

omit [IsStrictOrderedRing K] [Fintype A] in
theorem covered (i : Fin D) (x : A) : B.mask.covered i x ↔ B.marked i x := by
  classical
  simp [mask]

theorem excluded {i j : Fin D} {s : Finset A} {x : A}
    (hs : B.selected i s) (hx : x ∈ s) (hlt : i < j) : ¬ B.marked j x := by
  intro hm
  have hg := B.gap i s hs
  by_cases hn : j.val = i.val + 1
  · rcases hm with ho | ⟨t,ht,y,hy,he⟩
    · exact hg.free x hx (R.occupied_coarse (by omega) ho)
    have hxy : R.cell (i.val+2) x = R.cell (i.val+2) y := by simpa [hn] using he
    have hsub : s ⊆ t :=
      (B.gap j t ht).maximal s hg.convex (hg.coarsen (by omega))
        ⟨y,hy,hg.whole hx hxy⟩
    have hlen : (∑ a ∈ s, B.width a) ≤ ∑ a ∈ t, B.width a :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => B.nonneg a)
    exact not_le.mpr (B.separate i j hn)
      ((B.limits i s hs).1.trans (hlen.trans (B.limits j t ht).2))
  · exact hg.free x hx (R.occupied_coarse (by omega) (B.coarse hm))

theorem after_gap {i : Fin D} {s : Finset A} {x : A}
    (hs : B.selected i s) (hx : x ∈ s) : B.mask.cutoff x = i.val + 1 := by
  apply B.mask.gap
  · exact (B.covered i x).mpr (Or.inr ⟨s,hs,x,hx,rfl⟩)
  · intro j hlt
    exact Bool.eq_false_iff.mpr (fun hm => B.excluded hs hx hlt ((B.covered j x).mp hm))

/-- The selected gap is used only when its available part has old index i. -/
def Used (a : A → Status D) (i : Fin D) (s : Finset A) :=
  B.selected i s ∧ ∃ x ∈ s, (a x).threshold ≤ i.val ∧ (a x).index = i

omit [Fintype A] [IsStrictOrderedRing K] in
theorem same_parent {i : Fin D} {s : Finset A}
    (hs : B.selected i s) {x y : A} (hx : x ∈ s) (hy : y ∈ s) :
    (R.grid D).common i x y := by
  obtain ⟨z,_,hc⟩ := B.neighbor i s hs
  intro j hj
  exact R.nested (Fin.lt_def.mp hj) ((hc x hx).trans (hc y hy).symm)

omit [Fintype A] [IsStrictOrderedRing K] in
theorem shared_status {a : A → Status D} (h : (R.grid D).Coherent a)
    {i : Fin D} {s : Finset A} (hu : B.Used a i s)
    {x : A} (hx : x ∈ s) (ht : (a x).threshold ≤ i.val) : (a x).index = i := by
  obtain ⟨hs,y,hy,hy',hi⟩ := hu
  rw [h.sync i x y (B.same_parent hs hx hy) ht hy', hi]

/-- Every useful atom of a used gap freezes at the required index in
this step. The new threshold is exactly the successor, including when
this is the terminal threshold. -/
theorem freeze {a : A → Status D} (h : (R.grid D).Coherent a)
    {i : Fin D} {s : Finset A} (hu : B.Used a i s)
    {x : A} (hx : x ∈ s) (ht : (a x).threshold ≤ i.val)
    (z : Fin (Draw.samples D)) :
    Grid.resample a B.mask z x = ⟨i.val + 1,i⟩ := by
  have hi := B.shared_status h hu hx ht
  simp [Grid.resample, B.after_gap hu.1 hx, Status.renew,
    max_eq_right (ht.trans (Nat.le_succ _)), hi]

omit [Fintype A] [IsStrictOrderedRing K] in
theorem unique {a : A → Status D} (h : (R.grid D).Coherent a)
    {i j : Fin D} {s t : Finset A} (hu : B.Used a i s) (hv : B.Used a j t)
    {x : A} (hx : x ∈ s) (hx' : x ∈ t) (ht : (a x).threshold ≤ i.val)
    (ht' : (a x).threshold ≤ j.val) : i = j ∧ s = t := by
  have he := (B.shared_status h hu hx ht).symm.trans (B.shared_status h hv hx' ht')
  subst j
  have hs := B.gap i s hu.1
  have ht := B.gap i t hv.1
  exact ⟨rfl,Subset.antisymm
    (ht.maximal s hs.convex hs.free ⟨x,hx',hx⟩)
    (hs.maximal t ht.convex ht.free ⟨x,hx,hx'⟩)⟩

end Selection

end DSA.Reserve
