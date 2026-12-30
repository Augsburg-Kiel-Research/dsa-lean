/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveCore

/-!
# Imposed bands at a newly frozen cell

The coarser cell touching an envelope may miss the gap containing its
core. If the short current gap is unused then the core has been marked
earlier. At that earlier step the atom in the coarser cell was unmarked.
Thus its fine cell was free. The connectivity lemma places that atom in
the earlier gap as well, so the earlier gap could not have been selected.
Only long-gap endpoint cells remain after the local exclusions.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A K P : Type*} [LinearOrder A] [Fintype A] {D : ℕ}

namespace Row

variable (R : Row A) (i : ℕ)

/-- Some atom of the envelope belongs to a cell containing one end of t. -/
def touches (env t : Finset A) : Prop :=
  ∃ (hn : t.Nonempty) (x : A), x ∈ env ∧
    (R.cell i (t.min' hn) = R.cell i x ∨ R.cell i (t.max' hn) = R.cell i x)

theorem touches_fringe {env t : Finset A} {x : A} (hc : interval t)
    (hx : x ∈ env) (hf : x ∈ R.fringe i t) : R.touches i env t := by
  obtain ⟨ht,y,hy,he⟩ := mem_filter.mp hf
  have hn : t.Nonempty := ⟨x,ht⟩
  refine ⟨hn,x,hx,?_⟩
  rcases le_total y x with h | h
  · have hyl : y ≤ t.min' hn := le_of_not_gt fun hlt =>
      hy (hc (min'_mem _ _) ht hlt.le h)
    have eq := R.convex i hyl (min'_le _ _ ht) he.symm
    exact Or.inl (eq.symm.trans he.symm)
  · have hry : t.max' hn ≤ y := le_of_not_gt fun hlt =>
      hy (hc ht (max'_mem _ _) h hlt.le)
    exact Or.inr (R.convex i (le_max' _ _ ht) hry he).symm

omit [Fintype A] in
/-- An interval leaving another interval contains at least one of its ends. -/
theorem end_mem {env t : Finset A} (hn : t.Nonempty) (hc : interval t)
    (he : interval env) {x y : A} (hx : x ∈ env) (hxt : x ∉ t) (hy : y ∈ env)
    (hyt : y ∈ t) : t.min' hn ∈ env ∨ t.max' hn ∈ env := by
  rcases le_total x y with h | h
  · have hxl : x ≤ t.min' hn := le_of_not_gt fun hlt =>
      hxt (hc (min'_mem _ _) hyt hlt.le h)
    exact Or.inl (he hx hy hxl (min'_le _ _ hyt))
  · have hrx : t.max' hn ≤ x := le_of_not_gt fun hlt =>
      hxt (hc hyt (max'_mem _ _) h hlt.le)
    exact Or.inr (he hy hx (le_max' _ _ hyt) hrx)

omit [Fintype A] in
theorem touches_outside {env t : Finset A} (hc : interval t)
    (he : interval env) {x y : A} (hx : x ∈ env) (hxt : x ∉ t) (hy : y ∈ env)
    (hyt : y ∈ t) : R.touches i env t := by
  have hn : t.Nonempty := ⟨y,hyt⟩
  rcases end_mem hn hc he hx hxt hy hyt with h | h
  · exact ⟨hn,_,h,Or.inl rfl⟩
  · exact ⟨hn,_,h,Or.inr rfl⟩

end Row

namespace Selection

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R R' : Row A} {cur : Selection R K D} {old : Selection R' K D}
  {a : A → Status D} {i : Fin D} {env s : Finset A}

omit [IsStrictOrderedRing K] in
/-- At a newly frozen atom, every prior mask at this level was absent.
If the earlier gap contains the core then it contains that atom itself. -/
theorem prior_not_selected
    (hsame : R'.cell (i.val+2) = R.cell (i.val+2))
    (hkeep : ∀ x, old.marked i x → i.val < (a x).threshold)
    (hc : interval env) (hn : (R.core (i.val+2) env).Nonempty)
    {x : A} (hx : x ∈ env) (ha : (a x).threshold ≤ i.val)
    {t : Finset A} (ht : R'.Gap (i.val+2) t) (hsub : R.core (i.val+2) env ⊆ t) :
    ¬ old.selected i t := by
  have hno : ¬ old.marked i x := fun h => not_lt.mpr ha (hkeep x h)
  have hf : ¬ R'.occupied (i.val+2) x :=
    fun h => hno (Or.inl (R'.occupied_coarse (Nat.le_succ _) h))
  have he : R'.core (i.val+2) env = R.core (i.val+2) env := by
    simp only [Row.core, Row.fringe, hsame]
  rw [← he] at hn hsub
  have hxt := R'.connected _ hc hx hn ht hsub hf
  exact fun hs => hno (Or.inr ⟨t,hs,x,hxt,rfl⟩)

/-- The local consequences of excluding changes of the earlier envelopes
and the boundaries of parent cells. -/
structure Regular (cur : Selection R K D) (a : A → Status D) (i : Fin D)
    (env s : Finset A) (P : Type*) where
  row : P → Row A
  old : ∀ p, Selection (row p) K D
  grid : ∀ p, (row p).cell (i.val+2) = R.cell (i.val+2)
  width : ∀ p, (old p).width = cur.width
  lower : ∀ p, (old p).lower i = cur.lower i
  earlier : ∀ y ∈ env, i.val < (a y).threshold → ∃ p, (old p).marked i y
  kept : ∀ p z, (old p).marked i z → i.val < (a z).threshold
  free : ∀ p, (row p).free (i.val+2) s
  parent : ∀ x ∈ env, ∀ y ∈ s, (R.grid D).common i x y
  select : Demand.width cur.width s ≤ cur.upper i → cur.selected i s
  prior : ∀ p t, (row p).Gap (i.val+2) t → s ⊆ t →
    (old p).lower i ≤ Demand.width (old p).width t →
      Demand.width (old p).width t ≤ (old p).upper i → (old p).selected i t

/-- The gap containing the core is either used, or there is a long gap
at this or a previous step whose end cell meets the envelope. -/
theorem classify (reg : Regular cur a i env s P) (h : (R.grid D).Coherent a)
    (hc : interval env) (hn : (R.core (i.val+2) env).Nonempty)
    (hg : R.Gap (i.val+2) s) (hsub : R.core (i.val+2) env ⊆ s)
    (hl : cur.lower i ≤ Demand.width cur.width s)
    {x : A} (hx : x ∈ env) (ha : (a x).threshold ≤ i.val)
    (hj : (a x).index = i) (hm : cur.marked i x) :
    cur.Used a i s ∨
    (cur.upper i < Demand.width cur.width s ∧ R.touches (i.val+1) env s) ∨
    ∃ p t, (reg.row p).Gap (i.val+2) t ∧
      (reg.old p).upper i < Demand.width (reg.old p).width t ∧
      (reg.row p).touches (i.val+1) env t := by
  obtain ⟨y,hy⟩ := hn
  have hys := hsub hy
  have hye := ((R.mem_core _).mp hy).1
  rcases lt_or_ge (cur.upper i) (Demand.width cur.width s) with hlong | hshort
  · right; left
    refine ⟨hlong,?_⟩
    by_cases hxs : x ∈ s
    · have hns : ¬ cur.selected i s := fun hs => not_le.mpr hlong (cur.limits _ _ hs).2
      exact R.touches_fringe _ hg.convex hx (fringe_of_marked hg hns hxs hm)
    · exact R.touches_outside _ hg.convex hc hx hxs hye hys
  have hs := reg.select hshort
  rcases le_or_gt (a y).threshold i.val with hle | hgt
  · have he := h.sync i x y (reg.parent x hx y hys) ha hle
    exact Or.inl ⟨hs,y,hys,hle,he ▸ hj⟩
  obtain ⟨p,hp⟩ := reg.earlier y hye hgt
  obtain ⟨t,ht,hst⟩ := (reg.row p).find_gap _ hg.nonempty hg.convex (reg.free p)
  have hns := prior_not_selected (reg.grid p) (reg.kept p) hc ⟨y,hy⟩ hx ha ht (hsub.trans hst)
  have hl' : (reg.old p).lower i ≤ Demand.width (reg.old p).width t := by
    rw [reg.lower,reg.width]
    exact hl.trans (Demand.width_mono cur.nonneg hst)
  have hlong := lt_of_not_ge (fun h => hns (reg.prior p t ht hst hl' h))
  have hf := fringe_of_marked ht hns (hst hys) hp
  exact Or.inr (Or.inr ⟨p,t,ht,hlong,(reg.row p).touches_fringe _ ht.convex hye hf⟩)

end Selection

end DSA.Reserve
