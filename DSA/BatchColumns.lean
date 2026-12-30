/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchSearch

@[expose] public section

/-!
# Reusing the same address column at different times

For each retained job, record the individual blockers that ended
before its arrival. In one column, equal records can use one time
window. Unequal records put a blocker between the two windows.
-/
namespace DSA.Batch
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]

structure Columns (X : Instance ι) (S : Finset ι) (W H Z : ℝ) where
  height : 1 ≤ H
  cost : 0 ≤ Z
  address : ι → ℝ
  bounds : ∀ i ∉ S, 0 ≤ address i ∧ address i + X.height i ≤ H
  big : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → X.Meet i j →
    Separate (address i) (X.height i) (address j) (X.height j)
  keep : Finset ι
  subset : keep ⊆ S
  col : ι → ℕ
  left : ℕ → ℝ
  apart : ∀ b c, b ≠ c → Separate (left b) W (left c) W
  inside : ∀ i ∈ keep, 0 ≤ left (col i) ∧ left (col i)+W ≤ H
  free : ∀ i ∈ keep, ∀ j ∉ S, X.Meet i j →
    Separate (address j) (X.height j) (left (col i)) W
  load : ∀ b t, total X ((active X keep t).filter fun i => col i = b) ≤ W
  lost : ∀ t, total X (active X (S \ keep) t) ≤ Z

namespace Columns
variable {X : Instance ι} {S : Finset ι} {W H Z : ℝ} (C : Columns X S W H Z)

def blocks (j : ι) (b : ℕ) := j ∉ S ∧ ¬Separate (C.address j) (X.height j) (C.left b) W

def key (i : ι) : ℕ × Finset ι :=
  (C.col i,univ.filter fun j => C.blocks j (C.col i) ∧ X.stop j ≤ X.start i)

abbrev Label := ↥(C.keep.image C.key)

def fiber (r : C.Label) := C.keep.filter fun i => C.key i = r.val

theorem nonempty (r : C.Label) : (C.fiber r).Nonempty := by
  obtain ⟨i,hi,he⟩ := mem_image.mp r.property
  exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

def window (r : C.Label) : Window :=
  ⟨↑((C.fiber r).inf' (C.nonempty r) X.start : ℚ),↑((C.fiber r).sup' (C.nonempty r) X.stop : ℚ)⟩

theorem contains (r : C.Label) (i : ι) (hi : i ∈ C.fiber r) :
    Contains (C.window r) X i :=
  ⟨Rat.cast_le.mpr (inf'_le _ hi),Rat.cast_le.mpr (le_sup' _ hi)⟩

theorem label (r : C.Label) (j : ι) (hj : j ∈ r.val.2) : C.blocks j r.val.1 := by
  obtain ⟨i,_,he⟩ := mem_image.mp r.property
  rw [← he] at hj ⊢
  exact (mem_filter.mp hj).2.1

theorem passed (r : C.Label) (j : ι) (hj : j ∈ r.val.2) (t : ℚ)
    (ht : (C.window r).live t) : X.stop j ≤ t := by
  refine le_trans (b := (C.fiber r).inf' (C.nonempty r) X.start) ?_ (Rat.cast_le.mp ht.1)
  apply le_inf'
  intro i hi
  rw [← (mem_filter.mp hi).2] at hj
  exact (mem_filter.mp hj).2.2


theorem ahead (r : C.Label) (j : ι) (hb : C.blocks j r.val.1) (hj : j ∉ r.val.2) (t : ℚ)
    (ht : (C.window r).live t) : t < X.start j := by
  refine lt_of_lt_of_le (b := (C.fiber r).sup' (C.nonempty r) X.stop) (Rat.cast_lt.mp ht.2) ?_
  apply sup'_le
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [← he] at hb hj
  by_contra! h
  have hh : X.start i < X.stop j :=
    lt_of_not_ge fun hn => hj (mem_filter.mpr ⟨mem_univ _,hb,hn⟩)
  exact hb.2 (C.free i hi j hb.1 ⟨hh,h⟩)

theorem identical (r s : C.Label) (he : r.val.1 = s.val.1) (t : ℚ)
    (hr : (C.window r).live t) (hs : (C.window s).live t) : r = s := by
  have step (u v : C.Label) (hu : (C.window u).live t) (hv : (C.window v).live t)
      (e : u.val.1 = v.val.1) : u.val.2 ⊆ v.val.2 := by
    intro j hj
    by_contra hn
    have hb := C.label u j hj
    rw [e] at hb
    exact (not_lt.mpr (C.passed u j hj t hu))
      ((C.ahead v j hb hn t hv).trans (X.valid j))
  exact Subtype.ext (Prod.ext he (Subset.antisymm (step _ _ hr hs he) (step _ _ hs hr he.symm)))

theorem unblocked (r : C.Label) (j : ι) (hj : j ∉ S) (t : ℚ)
    (ht : X.Active j t) (hr : (C.window r).live t) :
    Separate (C.address j) (X.height j) (C.left r.val.1) W := by
  by_contra hn
  by_cases he : j ∈ r.val.2
  · exact (not_lt.mpr (C.passed r j he t hr)) ht.2
  · exact (not_lt.mpr ht.1) (C.ahead r j ⟨hj,hn⟩ he t hr)

end Columns
end
end DSA.Batch
