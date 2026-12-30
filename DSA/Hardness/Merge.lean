/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# A head merge in an integral packing

A unit cell is identified by its lower address. Keep the continuing
requests fixed and take the maximal gap containing the merged request.
It uses all but at most D available cells. Every request taller than D
that avoids the continuing requests must therefore lie in this gap,
even if it belongs to a different snapshot.
-/

namespace DSA.Hardness.Merge

open Finset

def cells (a h : ℕ) : Finset ℕ := Ico a (a+h)

theorem mem_cells {a h t : ℕ} : t ∈ cells a h ↔ a ≤ t ∧ t < a+h :=
  mem_Ico

theorem card_cells (a h : ℕ) : (cells a h).card = h := by
  simp [cells]

/-- The requests whose addresses are unchanged at the merge. -/
structure Fixed (J : Type*) (K D w : ℕ) where
  jobs : Finset J
  pos : J → ℕ
  height : J → ℕ
  positive : ∀ i ∈ jobs, 0 < height i
  bound : ∀ i ∈ jobs, pos i + height i ≤ K+D
  apart : ∀ i ∈ jobs, ∀ j ∈ jobs, i ≠ j →
    pos i + height i ≤ pos j ∨ pos j + height j ≤ pos i
  load : 3*w + ∑ i ∈ jobs, height i = K

variable {J : Type*} {K D w : ℕ} (s : Fixed J K D w)

namespace Fixed

def occupied : Finset ℕ :=
  s.jobs.biUnion fun i => cells (s.pos i) (s.height i)

def available : Finset ℕ := range (K+D) \ s.occupied

theorem mem_occupied {t : ℕ} :
    t ∈ s.occupied ↔ ∃ i ∈ s.jobs, s.pos i ≤ t ∧ t < s.pos i + s.height i := by
  simp only [occupied, mem_biUnion, mem_cells]

theorem card_available : s.available.card = 3*w+D := by
  have inside : s.occupied ⊆ range (K+D) := by
    intro t ht
    obtain ⟨i, hi, _, hlt⟩ := s.mem_occupied.mp ht
    exact mem_range.mpr (hlt.trans_le (s.bound i hi))
  have hd : (↑s.jobs : Set J).PairwiseDisjoint (fun i => cells (s.pos i) (s.height i)) := by
    intro i hi j hj hne
    refine disjoint_left.mpr ?_
    intro t ht hu
    have := mem_cells.mp ht
    have := mem_cells.mp hu
    rcases s.apart i hi j hj hne with h | h <;> omega
  rw [available, card_sdiff_of_subset inside, card_range, occupied, card_biUnion hd]
  simp only [card_cells]
  have := s.load
  omega

/-- Only the strip bound and non-overlap with continuing requests are
required. Other requests can differ between snapshots. -/
structure Fits (a h : ℕ) : Prop where
  bound : a+h ≤ K+D
  apart : ∀ i ∈ s.jobs, a+h ≤ s.pos i ∨ s.pos i+s.height i ≤ a

variable {s} {a h l r : ℕ}

theorem Fits.subset (f : s.Fits a h) : cells a h ⊆ s.available := by
  intro t ht
  obtain ⟨hl, hr⟩ := mem_cells.mp ht
  refine mem_sdiff.mpr ⟨mem_range.mpr (hr.trans_le f.bound), ?_⟩
  intro hb
  obtain ⟨i, hi, _, _⟩ := s.mem_occupied.mp hb
  rcases f.apart i hi with e | e <;> omega

/-- A maximal interval of available cells, with endpoints fixed by the
strip boundary or by one cell of a continuing request. -/
structure Gap (s : Fixed J K D w) (l r : ℕ) : Prop where
  order : l ≤ r
  bound : r ≤ K+D
  free : Ico l r ⊆ s.available
  left : l = 0 ∨ l-1 ∈ s.occupied
  right : r = K+D ∨ r ∈ s.occupied

theorem Fits.gap (f : s.Fits a h) : ∃ l r, s.Gap l r ∧ l ≤ a ∧ a+h ≤ r := by
  let L := insert 0 ((s.occupied.filter (fun t => t < a)).image (fun t => t+1))
  let R := insert (K+D) (s.occupied.filter (fun t => a+h ≤ t))
  have hL : L.Nonempty := ⟨0, mem_insert_self _ _⟩
  have hR : R.Nonempty := ⟨K+D, mem_insert_self _ _⟩
  let l := L.max' hL
  let r := R.min' hR
  have lm : l ∈ L := max'_mem _ _
  have rm : r ∈ R := min'_mem _ _
  have ll : l ≤ a ∧ (l = 0 ∨ l-1 ∈ s.occupied) := by
    rcases mem_insert.mp lm with h0 | hi
    · exact ⟨by omega, Or.inl h0⟩
    obtain ⟨t, ht, he⟩ := mem_image.mp hi
    obtain ⟨hb, ha⟩ := mem_filter.mp ht
    exact ⟨by omega, Or.inr (by rwa [show l-1 = t by omega])⟩
  have rr : a+h ≤ r ∧ (r = K+D ∨ r ∈ s.occupied) := by
    rcases mem_insert.mp rm with htop | hi
    · exact ⟨f.bound.trans_eq htop.symm, Or.inl htop⟩
    exact ⟨(mem_filter.mp hi).2, Or.inr (mem_filter.mp hi).1⟩
  have top : r ≤ K+D := min'_le R _ (mem_insert_self _ _)
  refine ⟨l, r, ⟨by omega, top, ?_, ll.2, rr.2⟩, ll.1, rr.1⟩
  intro t ht
  obtain ⟨htl, htr⟩ := mem_Ico.mp ht
  refine mem_sdiff.mpr ⟨mem_range.mpr (htr.trans_le top), ?_⟩
  intro hb
  by_cases ha : t < a
  · have hm : t+1 ∈ L := mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hb,ha⟩))
    have : t+1 ≤ l := le_max' L _ hm
    omega
  by_cases he : a+h ≤ t
  · have hm : t ∈ R := mem_insert_of_mem (mem_filter.mpr ⟨hb,he⟩)
    have : r ≤ t := min'_le R _ hm
    omega
  exact (mem_sdiff.mp (f.subset (mem_cells.mpr ⟨by omega,by omega⟩))).2 hb

/-- Every continuing request lies wholly to one side of the gap. -/
theorem Gap.sides (g : s.Gap l r) (hne : l < r) (i : J) (hi : i ∈ s.jobs) :
    s.pos i+s.height i ≤ l ∨ r ≤ s.pos i := by
  by_contra! h
  have hp := s.positive i hi
  let t := max (s.pos i) l
  have hb : t ∈ s.occupied := s.mem_occupied.mpr
    ⟨i, hi, by unfold t; omega, by unfold t; omega⟩
  have ht : t ∈ Ico l r := mem_Ico.mpr ⟨by unfold t; omega, by unfold t; omega⟩
  exact (mem_sdiff.mp (g.free ht)).2 hb

/-- Count all available cells outside the gap, including those between
two continuing jobs and those at either edge of the strip. -/
theorem Gap.account (g : s.Gap l r) :
    r-l + (s.available \ Ico l r).card = 3*w+D := by
  have hb := card_le_card g.free
  rw [card_sdiff_of_subset g.free, s.card_available, Nat.card_Ico]
  rw [s.card_available, Nat.card_Ico] at hb
  omega

/-- The gap boundaries prevent a request that touches the gap from
extending beyond it. -/
theorem Gap.contains (g : s.Gap l r) (f : s.Fits a h)
    (hl : l ≤ a+h) (hr : a ≤ r) : l ≤ a ∧ a+h ≤ r := by
  constructor
  · rcases g.left with hz | hb
    · omega
    by_contra! ha
    have ht : l-1 ∈ cells a h := mem_cells.mpr ⟨by omega, by omega⟩
    exact (mem_sdiff.mp (f.subset ht)).2 hb
  · rcases g.right with ht | hb
    · exact f.bound.trans_eq ht.symm
    by_contra! he
    have ht : r ∈ cells a h := mem_cells.mpr ⟨hr, he⟩
    exact (mem_sdiff.mp (f.subset ht)).2 hb

/-- A request taller than the space outside this gap is forced into it. -/
theorem Gap.forced (g : s.Gap l r) (f : s.Fits a h)
    (large : (s.available \ Ico l r).card < h) : l ≤ a ∧ a+h ≤ r := by
  by_contra hc
  have hs : cells a h ⊆ s.available \ Ico l r := by
    intro t ht
    refine mem_sdiff.mpr ⟨f.subset ht, ?_⟩
    intro hg
    have := mem_cells.mp ht
    have := mem_Ico.mp hg
    exact hc (g.contains f (by omega) (by omega))
  have := card_le_card hs
  rw [card_cells] at this
  omega

end Fixed

/-- The same maximal gap contains both departing requests, the merged
request, and every subsequent request taller than D that avoids the
continuing jobs. The head begins at x, the waiting job at y and the
merged request at z. -/
structure Region (s : Fixed J K D w) (x y z l r : ℕ) : Prop where
  gap : s.Gap l r
  width : 3*w ≤ r-l ∧ r-l ≤ 3*w+D
  outside : (s.available \ Ico l r).card ≤ D
  head : l ≤ x ∧ x+w ≤ r
  waiting : l ≤ y ∧ y+2*w ≤ r
  merged : l ≤ z ∧ z+3*w ≤ r
  order : x+w ≤ y ∨ y+2*w ≤ x
  adjacent : ∀ i ∈ s.jobs,
    s.pos i + s.height i ≤ min x y ∨ max (x+w) (y+2*w) ≤ s.pos i
  confined : ∀ a h, D < h → s.Fits a h → l ≤ a ∧ a+h ≤ r

variable {x y z l r : ℕ}

/-- Adjacency already follows with the weaker excess bound D < w. -/
theorem merge (small : D < w) (head : s.Fits x w) (wait : s.Fits y (2*w))
    (separate : x+w ≤ y ∨ y+2*w ≤ x) (after : s.Fits z (3*w)) :
    ∃ l r, Region s x y z l r := by
  obtain ⟨l,r,g,hzl,hzr⟩ := after.gap
  have account := g.account
  have outside : (s.available \ Ico l r).card ≤ D := by omega
  have all_in (a h : ℕ) (large : D < h) (f : s.Fits a h) : l ≤ a ∧ a+h ≤ r :=
    g.forced f (outside.trans_lt large)
  have hx := all_in x w small head
  have hy := all_in y (2*w) (by omega) wait
  refine ⟨l,r,g,⟨by omega, by omega⟩,outside,hx,hy,⟨hzl,hzr⟩,separate,?_,all_in⟩
  intro i hi
  rcases g.sides (by omega) i hi with h | h <;> omega

/-- In the head construction the unused length in the gap is less
than one unit of the subsequent division. Even the smallest arrival
of that division, of height 3 times this unit, is confined. -/
theorem head_merge (small : D < w/7) (head : s.Fits x w) (wait : s.Fits y (2*w))
    (separate : x+w ≤ y ∨ y+2*w ≤ x) (after : s.Fits z (3*w)) :
    ∃ l r, Region s x y z l r ∧ r-l-3*w < w/7 ∧
      ∀ a h, 3*(w/7) ≤ h → s.Fits a h → l ≤ a ∧ a+h ≤ r := by
  obtain ⟨l,r,g⟩ := merge s (by omega) head wait separate after
  have := g.width
  exact ⟨l,r,g,by omega,fun a h hmin => g.confined a h (by omega)⟩

end DSA.Hardness.Merge
