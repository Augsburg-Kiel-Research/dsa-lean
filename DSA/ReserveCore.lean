/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveWaste

/-!
# Full fine cells in an envelope

The core of an envelope excludes the cells at its two ends unless they
are wholly contained in the envelope. Between any atom x of the envelope
and a core atom, every atom belongs to the cell of x or to the core.
This gives a direct test that a former selected gap containing the core
would have covered the coarser cell touching x.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A K : Type*} [LinearOrder A] [Fintype A] {D : ℕ}

namespace Row

variable (R : Row A) (i : ℕ)

def core (s : Finset A) := s \ R.fringe i s

theorem mem_core {s : Finset A} {x : A} :
    x ∈ R.core i s ↔ x ∈ s ∧ ∀ y, R.cell i x = R.cell i y → y ∈ s := by
  simp only [core,fringe,mem_sdiff,mem_filter]
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨hx,fun y he => by_contra fun hy => hn ⟨hx,y,hy,he⟩⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun ⟨_,y,hy,he⟩ => hy (h y he)⟩

theorem core_whole {s : Finset A} {x y : A} (hx : x ∈ R.core i s)
    (he : R.cell i x = R.cell i y) : y ∈ R.core i s := by
  have hh := ((R.mem_core i).mp hx).2
  exact (R.mem_core i).mpr ⟨hh y he,fun z hz => hh z (he.trans hz)⟩

/-- An atom of an interval between two distinct endpoint cells lies
in a cell wholly contained in the interval. -/
theorem between {s : Finset A} (hc : interval s) {x y z : A}
    (hx : x ∈ s) (hz : z ∈ s) (h₁ : x ≤ y) (h₂ : y ≤ z)
    (hl : R.cell i x ≠ R.cell i y) (hr : R.cell i z ≠ R.cell i y) :
    y ∈ R.core i s := by
  apply (R.mem_core i).mpr
  refine ⟨hc hx hz h₁ h₂,?_⟩
  intro t ht
  have hxt : x ≤ t := le_of_not_gt fun h =>
    hl ((R.convex i h.le h₁ ht.symm).symm.trans ht.symm)
  have htz : t ≤ z := le_of_not_gt fun h =>
    hr (R.convex i h₂ h.le ht).symm
  exact hc hx hz hxt htz

theorem core_interval {s : Finset A} (hc : interval s) : interval (R.core i s) := by
  intro x y z hx hz h₁ h₂
  by_cases hl : R.cell i x = R.cell i y
  · exact R.core_whole i hx hl
  by_cases hr : R.cell i z = R.cell i y
  · exact R.core_whole i hz hr
  exact R.between i hc ((R.mem_core i).mp hx).1 ((R.mem_core i).mp hz).1 h₁ h₂ hl hr

theorem side {s : Finset A} (hc : interval s) {x y z : A}
    (hx : x ∈ s) (hz : z ∈ R.core i s)
    (hy : x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x) :
    R.cell i x = R.cell i y ∨ y ∈ R.core i s := by
  by_cases hl : R.cell i x = R.cell i y
  · exact Or.inl hl
  right
  by_cases hr : R.cell i z = R.cell i y
  · exact R.core_whole i hz hr
  have hz' := ((R.mem_core i).mp hz).1
  rcases hy with h | h
  · exact R.between i hc hx hz' h.1 h.2 hl hr
  · exact R.between i hc hz' hx h.1 h.2 hr hl

/-- A free endpoint cell together with a free core connects the endpoint
to the unique maximal gap containing that core. -/
theorem connected {s t : Finset A} (hc : interval s) {x : A}
    (hx : x ∈ s) (hne : (R.core i s).Nonempty)
    (ht : R.Gap i t) (hsub : R.core i s ⊆ t) (hf : ¬ R.occupied i x) : x ∈ t := by
  obtain ⟨z,hz⟩ := hne
  let seg := univ.filter fun y => min x z ≤ y ∧ y ≤ max x z
  have cv : interval seg := by
    intro a b d ha hd hab hbd
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1.trans hab,
      hbd.trans (mem_filter.mp hd).2.2⟩
  have free : R.free i seg := by
    intro y hy ho
    have hh := (mem_filter.mp hy).2
    have h : x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x := by
      rcases le_total x z with he | he
      · exact Or.inl (by simpa [min_eq_left he,max_eq_right he] using hh)
      · exact Or.inr (by simpa [min_eq_right he,max_eq_left he] using hh)
    rcases R.side i hc hx hz h with he | he
    · exact hf (R.occupied_whole he ho)
    · exact ht.free y (hsub he) ho
  have hs : ∃ y, y ∈ t ∧ y ∈ seg :=
    ⟨z,hsub hz,mem_filter.mpr ⟨mem_univ _,min_le_right _ _,le_max_right _ _⟩⟩
  exact ht.maximal seg cv free hs
    (mem_filter.mpr ⟨mem_univ _,min_le_left _ _,le_max_left _ _⟩)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem core_width {w : A → K} (hw : ∀ x, 0 ≤ w x) {cell : K}
    (hcell : ∀ x, Demand.width w (univ.filter fun y => R.cell i x = R.cell i y) ≤ cell)
    {s : Finset A} (hne : s.Nonempty) (hc : interval s) :
    Demand.width w s - 2*cell ≤ Demand.width w (R.core i s) := by
  have hf := Demand.fringe_width R i hne hc hw hcell
  have he : Demand.width w (R.core i s) + Demand.width w (R.fringe i s) = Demand.width w s :=
    sum_sdiff (filter_subset _ _)
  linarith

theorem core_gap {w : A → K} (hw : ∀ x, 0 ≤ w x) {cell lower : K}
    (hcell : ∀ x, Demand.width w (univ.filter fun y => R.cell i x = R.cell i y) ≤ cell)
    {s : Finset A} (hne : s.Nonempty) (hc : interval s)
    (hl : 0 < lower) (hwid : lower ≤ Demand.width w s - 2*cell)
    (hfree : ∀ x ∈ R.core i s, ¬ R.occupied i x) :
    (R.core i s).Nonempty ∧
      ∃ t, R.Gap i t ∧ R.core i s ⊆ t ∧ lower ≤ Demand.width w t := by
  have hp := hwid.trans (R.core_width i hw hcell hne hc)
  have hn : (R.core i s).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    have := hl.trans_le hp
    simp [he,Demand.width] at this
  obtain ⟨t,ht,hsub⟩ := R.find_gap i hn (R.core_interval i hc) hfree
  exact ⟨hn,t,ht,hsub,hp.trans (Demand.width_mono hw hsub)⟩

end Row

end DSA.Reserve
