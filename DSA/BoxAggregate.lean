/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxFamilies

@[expose] public section

/-!
# Aggregate heights on ordinary hulls

Apply the two-witness estimate to the total nominal height on each
ordinary hull. Different groups with identical endpoints retain distinct
labels throughout.
-/

namespace DSA.Box.Ordinary

open Finset Availability

variable {ι : Type} (X : Instance ι)

/-- Restrict to a given finite family without changing any input data. -/
def restrictTo (I : Finset ι) : Instance ↥I where
  start i := X.start i
  stop i := X.stop i
  height i := X.height i
  valid i := X.valid i
  pos i := X.pos i

theorem restrict_load (I : Finset ι) (w : ι → ℚ) (t : ℚ) :
    load (restrictTo X I) (fun i => w i) t = ∑ i ∈ here X I t, w i := by
  rw [here,sum_filter,← sum_finset_coe]
  rfl

variable [DecidableEq ι] (τ : ℚ) (J S : Finset ι) (G : Finset (Finset ι))

structure Plan where
  family : Family X τ J S G
  box : ↥G → ι → ℕ
  offset : ↥G → ι → ℚ
  filled : ∀ C : ↥G, Filling X C.val (τ^18) (τ^40) (box C) (offset C)

variable {X τ J S G}

theorem Family.plan (h : Family X τ J S G) (ht : 0 < τ) (hh : ∀ i ∈ J, X.height i ≤ τ^40) :
    Nonempty (Plan X τ J S G) := by
  have hw (C : ↥G) (i : ι) (hi : i ∈ C.val) := hh i (mem_sdiff.mp (h.mem C.property hi)).1
  choose b y hy using (fun C : ↥G => fill X C.val (show 0 < τ^18 by positivity) (hw C))
  exact ⟨⟨h,b,y,hy⟩⟩

namespace Plan

variable (P : Plan X τ J S G)

def occupied (C : ↥G) : Finset ℕ := C.val.image (P.box C)

theorem occupied_pos (C : ↥G) : 0 < (P.occupied C).card :=
  card_pos.mpr ((P.family.nonempty _ C.property).image _)

noncomputable def aggregate (ht : 0 < τ) : Instance ↥G where
  start C := (onHulls X).start C.val.toList
  stop C := (onHulls X).stop C.val.toList
  height C := (P.occupied C).card * τ^18
  valid C := (onHulls X).valid C.val.toList
  pos C := mul_pos (by exact_mod_cast P.occupied_pos C) (pow_pos ht _)

theorem active (ht : 0 < τ) (C : ↥G) (t : ℚ) :
    (P.aggregate ht).Active C t ↔ ∃ j ∈ C.val, X.Active j t := by
  obtain ⟨m,hm⟩ := P.family.pivot _ C.property
  obtain ⟨i,hi⟩ := P.family.nonempty _ C.property
  have hn : C.val.toList ≠ [] := List.ne_nil_of_mem (mem_toList.mpr hi)
  apply (onHulls_active X hn t).trans
  rw [hull_active X (c := m) (fun i hi => hm _ (mem_toList.mp hi))]
  simp [List.any_eq_true,DSA.Box.active]

include P in
theorem some_group (i : ↥(J \ S)) : ∃ C : ↥G, i.val ∈ C.val := by
  have hi : i.val ∈ G.biUnion id := (congrArg (fun U => i.val ∈ U) P.family.partition).mpr i.property
  obtain ⟨C,hc,h⟩ := mem_biUnion.mp hi
  exact ⟨⟨C,hc⟩,h⟩

noncomputable def owner (i : ↥(J \ S)) : ↥G := (P.some_group i).choose

theorem mem_owner (i : ↥(J \ S)) : i.val ∈ (P.owner i).val := (P.some_group i).choose_spec

theorem owner_eq (i : ↥(J \ S)) (C : ↥G) :
    P.owner i = C ↔ i.val ∈ C.val := by
  constructor
  · intro h
    rw [← h]
    exact P.mem_owner i
  · intro h
    exact Subtype.ext (P.family.unique _ (P.owner i).property _ C.property i.val (P.mem_owner i) h)

theorem collected (C : ↥G) :
    collect P.owner (restrictTo X (J \ S)).height C = ∑ i ∈ C.val, X.height i := by
  unfold collect
  simp_rw [P.owner_eq]
  change (∑ i : ↥(J \ S), if i.val ∈ C.val then X.height i.val else 0) = _
  apply Eq.trans (sum_finset_coe (fun i => if i ∈ C.val then X.height i else 0) (J \ S))
  rw [← sum_filter]
  have he : (J \ S).filter (fun i => i ∈ C.val) = C.val := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨P.family.mem C.property hi,hi⟩⟩
  rw [he]

theorem inactive_bound (ht : 0 < τ) (t : ℚ) :
    inactive (restrictTo X (J \ S)) (P.aggregate ht) P.owner t ≤
      ∑ i ∈ absent X G t, X.height i := by
  classical
  let f := fun i => if i ∈ absent X G t then X.height i else 0
  have hs : (J \ S).filter (fun i => i ∈ absent X G t) = absent X G t := by
    ext i
    rw [mem_filter]
    refine ⟨And.right,fun hi => ⟨?_,hi⟩⟩
    obtain ⟨C,hc,hi⟩ := mem_biUnion.mp hi
    exact P.family.mem (mem_filter.mp hc).1 (mem_filter.mp hi).1
  calc
    _ ≤ ∑ i : ↥(J \ S), f i.val := by
      apply sum_le_sum
      intro i _
      split
      · rename_i h
        have hg := (P.active ht _ t).mp h.1
        have hi : i.val ∈ absent X G t := mem_biUnion.mpr
          ⟨_,mem_filter.mpr ⟨(P.owner i).property,hg⟩,mem_filter.mpr ⟨P.mem_owner i,h.2⟩⟩
        exact (ite_eq_left hi).symm.le
      · unfold f
        split <;> first | exact (X.pos _).le | exact le_rfl
    _ = _ := by apply Eq.trans (sum_finset_coe f (J \ S)); unfold f; rw [← sum_filter,hs]

theorem padding_bound (ht : 0 < τ) (t : ℚ) :
    load (P.aggregate ht) (padding (restrictTo X (J \ S)) (P.aggregate ht) P.owner) t ≤
      ((present X G t).card : ℚ) * τ^18 := by
  let w := fun C : Finset ι => if ∃ j ∈ C, X.Active j t then τ^18 else 0
  calc
    _ ≤ ∑ C : ↥G, w C.val := by
      apply sum_le_sum
      intro C _
      unfold w
      simp only [P.active ht]
      split
      · unfold padding
        rw [P.collected]
        apply max_le (by positivity)
        exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact (P.filled C).nominal)
      · exact le_rfl
    _ = _ := by
      apply Eq.trans (sum_finset_coe w G)
      unfold w
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl

variable [Fintype ι]

theorem errors (ht : 0 < τ) (hpeak : X.peak ≤ 1) :
    Errors (restrictTo X (J \ S)) (P.aggregate ht) P.owner (2*τ^3) (4*τ^3) :=
  ⟨fun t => (P.inactive_bound ht t).trans (P.family.bounds ht hpeak t).1,
   fun t => (P.padding_bound ht t).trans (P.family.bounds ht hpeak t).2⟩

end Plan
end DSA.Box.Ordinary
