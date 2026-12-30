/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPriorities

@[expose] public section

/-!
# Correctness of the assembled sorted mark vector
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}
variable {ms : List ℚ}

def marks (X : Instance ℕ) (xs ys : List ℕ) :=
  Box.Algorithm.markers X ys.toFinset xs (Box.Fast.median X xs)

def codes (X : Instance ℕ) (d : ℕ) (xs ys : List ℕ) :=
  Dispatch.priority d (marks X xs ys)

theorem mem_seed (i : ℕ) (l r : ℕ → ℕ) (xs ys : List ℕ) :
    i ∈ seed l r xs ys ↔ i = Marks.starts l xs ∨
      ∃ j ∈ Marks.selected l r xs ys, i = l j ∨ i = r j := by
  simp [seed,Marks.pairs]

theorem seed_sorted (h : Recover.Ranked X l r) (xs ys : List ℕ) :
    ((seed l r xs ys).toFinset.sort.map (fun i : ℕ => (i:ℚ))) = marks X xs ys := by
  rw [marks,Marks.marks_eq h]
  apply List.SortedLT.eq_of_mem_iff _ (Finset.sortedLT_sort _)
  · intro z
    simp only [List.mem_map,Finset.mem_sort,List.mem_toFinset,mem_seed,Finset.mem_insert,
      Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases hi with rfl|⟨j,hj,rfl|rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨j,hj,rfl⟩)
      · exact .inr (.inr ⟨j,hj,rfl⟩)
    · rintro (rfl|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
      · exact ⟨_,.inl rfl,rfl⟩
      · exact ⟨_,.inr ⟨_,hj,.inl rfl⟩,rfl⟩
      · exact ⟨_,.inr ⟨_,hj,.inr rfl⟩,rfl⟩
  · rw [List.sortedLT_iff_pairwise]
    exact (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)).map _
      (fun a b ha => Nat.cast_lt.mpr ha)

theorem seed_eq (h : Recover.Ranked X l r) (xs ys : List ℕ) :
    (seed l r xs ys).toFinset.sort = (marks X xs ys).map Dispatch.mark := by
  rw [← seed_sorted h]
  simp [Function.comp_def,Dispatch.mark]

theorem seed_length (l r : ℕ → ℕ) (xs ys : List ℕ) :
    (seed l r xs ys).length ≤ 1+2*ys.length := by
  rw [seed,List.length_cons,Marks.pairs_length]
  have hh : (Marks.selected l r xs ys).length ≤ ys.length := List.length_filter_le _ _
  omega

theorem seed_bound (h : Input B W n X l r m) (hx : Labels n xs) (hy : Labels n ys) :
    ∀ i ∈ seed l r xs ys, i ≤ W := by
  intro i hi
  rcases (mem_seed _ _ _ _ _).mp hi with rfl|⟨j,hj,rfl|rfl⟩
  · unfold Marks.starts
    split
    · exact (h.cap _ (hx _ (List.getElem_mem _))).1.le
    · exact Nat.zero_le _
  · exact (h.cap _ (hy _ (List.mem_filter.mp hj).1)).1.le
  · exact (h.cap _ (hy _ (List.mem_filter.mp hj).1)).2

theorem marks_length (h : Recover.Ranked X l r) (xs ys : List ℕ) :
    (marks X xs ys).length ≤ 1+2*ys.length := by
  rw [← seed_sorted h,List.length_map,Finset.length_sort]
  exact (List.toFinset_card_le _).trans (seed_length _ _ _ _)

end DSA.RAM.UnitHeap
