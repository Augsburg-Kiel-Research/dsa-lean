/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchColumns

@[expose] public section

/-!
# A comparison from whole-column assignments
-/
namespace DSA.Batch.Columns
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {X : Instance ι} {S : Finset ι} {W H Z : ℝ}
    (C : Columns X S W H Z)

def dest (i : ι) : Option C.Label :=
  if hi : i ∈ C.keep then some ⟨C.key i,mem_image.mpr ⟨i,hi,rfl⟩⟩ else none

def assign (i : ι) (r : Option C.Label) : ℝ :=
  if C.dest i = r then X.height i else 0

theorem member {i : ι} {r : C.Label} (h : C.dest i = some r) : i ∈ C.fiber r := by
  unfold dest at h
  split at h
  · rename_i hi
    exact mem_filter.mpr ⟨hi,congrArg Subtype.val (Option.some.inj h)⟩
  · contradiction

theorem portions : Portions X S C.window C.assign where
  nonneg i _ r := by unfold assign; split; exact (X.height_pos i).le; exact le_rfl
  sum i _ := by simp [assign]
  allowed i _ r h := by
    have hh : C.dest i = some r := by
      by_contra hn
      simp [assign,hn] at h
    exact C.contains r i (C.member hh)

theorem load_eq (r : Option C.Label) (t : ℚ) :
    atTime X S C.assign r t = total X ((active X S t).filter fun i => C.dest i = r) := by
  rw [total,sum_filter]
  rfl

theorem rooms (r : C.Label) (t : ℚ) : atTime X S C.assign (some r) t ≤ W := by
  rw [C.load_eq]
  apply le_trans _ (C.load r.val.1 t)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (X.height_pos i).le)
  intro i hi
  obtain ⟨ht,he⟩ := mem_filter.mp hi
  obtain ⟨hk,hr⟩ := mem_filter.mp (C.member he)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,(mem_filter.mp ht).2⟩,congrArg Prod.fst hr⟩

theorem extra (t : ℚ) : atTime X S C.assign none t ≤ Z := by
  rw [C.load_eq]
  apply le_trans _ (C.lost t)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (X.height_pos i).le)
  intro i hi
  obtain ⟨ht,he⟩ := mem_filter.mp hi
  obtain ⟨hs,ha⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,fun h => by simp [dest,h] at he⟩,ha⟩

def comparison : Comparison X S W H Z C.Label where
  height := C.height
  cost := C.cost
  windows := C.window
  width _ := W
  start r := C.left r.val.1
  wide _ := le_rfl
  valid r := by
    obtain ⟨i,hi,he⟩ := mem_image.mp r.property
    rw [← he]
    exact C.inside i hi
  apart r s hn t hr hs := C.apart _ _ fun he => hn (C.identical r s he t hr hs)
  address := C.address
  bounds := C.bounds
  big := C.big
  free i hi r t := C.unblocked r i hi t
  share := C.assign
  portions := C.portions
  rooms := C.rooms
  extra := C.extra

theorem bound {p : Params} (c : Columns X (small p X) p.W H Z) : benchmark p X ≤ H+Z :=
  benchmark_le p X c.comparison

end
end DSA.Batch.Columns
