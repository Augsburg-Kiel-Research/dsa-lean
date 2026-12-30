/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxDistribute
public import DSA.BoxPivot

@[expose] public section

/-!
# Temporal components of an auxiliary box

Separate uses of the same row number in different gaps are independent.
A connected component of overlapping jobs in one row has no temporal
hole. It therefore corresponds to a single request with a fixed assignment
over its hull. Different components of the same row never meet.
-/

namespace DSA.Box.Auxiliary

open Finset Relation

variable {ι : Type} (X : Instance ι) (S : Finset ι) (r : ι → ℕ)

def link (i j : ι) := i ∈ S ∧ j ∈ S ∧ r i = r j ∧ X.Meet i j

def connected (i j : ι) := ReflTransGen (link X S r) i j

noncomputable def component (i : ι) : Finset ι := by
  classical
  exact S.filter (connected X S r i)

noncomputable def components : Finset (Finset ι) := by
  classical
  exact S.image (component X S r)

variable {X S r} {i j : ι} {C U : Finset ι}

theorem mem_component : j ∈ component X S r i ↔ j ∈ S ∧ connected X S r i j := by
  classical
  exact mem_filter

theorem mem_components : C ∈ components X S r ↔ ∃ i ∈ S, component X S r i = C := by
  classical
  exact mem_image

theorem components_count (X : Instance ι) (S : Finset ι) (r : ι → ℕ) :
    (components X S r).card ≤ S.card := by
  classical
  exact card_image_le

theorem linked_symm (h : connected X S r i j) : connected X S r j i := by
  unfold connected at *
  induction h with
  | refl => exact .refl
  | tail _ hl hr =>
    exact ReflTransGen.head ⟨hl.2.1,hl.1,hl.2.2.1.symm,X.meet_symm hl.2.2.2⟩ hr

theorem linked_equal {α : Type} {v : ι → α} (h : connected X S r i j)
    (hv : ∀ a b, link X S r a b → v a = v b) : v i = v j := by
  unfold connected at h
  induction h with
  | refl => rfl
  | tail _ hl hr => exact hr.trans (hv _ _ hl)

theorem component_self (X : Instance ι) (r : ι → ℕ) (hi : i ∈ S) :
    i ∈ component X S r i := mem_component.mpr ⟨hi,ReflTransGen.refl⟩

theorem component_eq (h : connected X S r i j) : component X S r i = component X S r j := by
  ext a
  rw [mem_component,mem_component]
  exact and_congr_right (fun _ =>
    ⟨fun ha => (linked_symm h).trans ha,fun ha => h.trans ha⟩)

theorem component_nonempty (hc : C ∈ components X S r) : C.Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_components.mp hc
  exact ⟨i,component_self X r hi⟩

theorem component_of (hc : C ∈ components X S r) (hi : i ∈ C) :
    i ∈ S ∧ component X S r i = C := by
  obtain ⟨j,_,rfl⟩ := mem_components.mp hc
  exact ⟨(mem_component.mp hi).1,(component_eq (mem_component.mp hi).2).symm⟩

theorem component_linked (hc : C ∈ components X S r) (hi : i ∈ C) (hj : j ∈ C) :
    connected X S r i j := by
  rw [← (component_of hc hi).2] at hj
  exact (mem_component.mp hj).2

theorem component_row (hc : C ∈ components X S r) (hi : i ∈ C) (hj : j ∈ C) : r i = r j :=
  linked_equal (component_linked hc hi hj) (fun _ _ h => h.2.2.1)

theorem components_cover (i : ι) (hi : i ∈ S) (X : Instance ι) (r : ι → ℕ) :
    ∃! C, C ∈ components X S r ∧ i ∈ C := by
  exact ⟨_,⟨mem_components.mpr ⟨i,hi,rfl⟩,component_self X r hi⟩,
    fun _ h => (component_of h.1 h.2).2.symm⟩

theorem join_if_meet (hc : C ∈ components X S r) (hu : U ∈ components X S r)
    (hi : i ∈ C) (hj : j ∈ U) (he : r i = r j) (hm : X.Meet i j) : C = U := by
  obtain ⟨hi',hc'⟩ := component_of hc hi
  obtain ⟨hj',hu'⟩ := component_of hu hj
  exact hc'.symm.trans ((component_eq (i := i) (j := j) (X := X) (r := r)
    (S := S) (ReflTransGen.single ⟨hi',hj',he,hm⟩)).trans hu')

/-- Propagate the predicate "has started by t" along a chain of overlapping
intervals. A change would witness a request active at t. -/
theorem component_hull (hc : C ∈ components X S r) (t : ℚ) :
    hull X t C.toList = true ↔ ∃ i ∈ C, X.Active i t := by
  constructor
  · intro hh
    by_contra hn
    obtain ⟨⟨i,hi,hsi⟩,⟨j,hj,hjt⟩⟩ := (hull_iff _ _ _).mp hh
    have hi' := mem_toList.mp hi
    have hj' := mem_toList.mp hj
    have h := component_linked hc hi' hj'
    have hstart : X.start j ≤ t := by
      unfold connected at h
      clear hj hj' hjt
      induction h with
      | refl => exact hsi
      | @tail a b h' hl ih =>
        have ha : a ∈ C := by
          rw [← (component_of hc hi').2]
          exact mem_component.mpr ⟨hl.1,h'⟩
        have hstop : X.stop a ≤ t := le_of_not_gt (fun h => hn ⟨a,ha,ih,h⟩)
        exact hl.2.2.2.2.le.trans hstop
    exact hn ⟨j,hj',hstart,hjt⟩
  · rintro ⟨i,hi,ha⟩
    exact hull_contains X (mem_toList.mpr hi) ha

end DSA.Box.Auxiliary
