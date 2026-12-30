/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ClauseTimeRank

@[expose] public section

/-!
# Cyclic successor on a flattened formula

Occurrences are ranked by their original positions among the
literals of the same variable. In a singleton list the last position
and the first coincide.
-/

namespace DSA.Hardness.Wire
open Triples Triples.OccurrenceOrder
open Triples.ClauseInput (ranks ranks_sorted)

abbrev FormulaTable := List (ℕ × Bool)

def nextPosition (t : FormulaTable) (k : ℕ) :=
  let v := ranks t (t.getD k (0,false)).1
  let j := v.idxOf k+1
  v.getD (if j < v.length then j else 0) 0

variable {M V : ℕ} {F : Formula M V} {t : FormulaTable}

structure Represents (t : FormulaTable) (F : Formula M V) : Prop where
  length : t.length = M*3
  entry : ∀ i : Occ M, t.getD (finProdFinEquiv i).val (0,false) =
    ((F.var i).val,F.want i)

namespace Represents
variable (h : Represents t F)
include h

theorem read (k : Fin (M*3)) :
    t.getD k.val (0,false) =
      ((F.var (finProdFinEquiv.symm k)).val,F.want (finProdFinEquiv.symm k)) := by
  simpa only [Equiv.apply_symm_apply] using h.entry (finProdFinEquiv.symm k)

theorem ranked (x : Fin V) :
    ranks t x.val = ((positions F x).sort).map Fin.val := by
  apply (ranks_sorted _ _).eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact (positions F x).sortedLT_sort.pairwise
  · intro j
    rw [ranks,List.mem_filter,List.mem_range,h.length,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨le,e⟩
      let k : Fin (M*3) := ⟨j,le⟩
      refine ⟨k, (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      apply Fin.ext
      change (t.getD k.val (0,false)).1 = x.val at e
      rw [h.read] at e
      exact e
    · rintro ⟨k,hk,rfl⟩
      have := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hk)).2
      rw [h.read,this]
      exact ⟨k.isLt,rfl⟩

theorem atRank (x : Fin V) (k : Fin (positions F x).card) :
    (ranks t x.val).getD k.val 0 = (finProdFinEquiv (enumerate F ⟨x,k⟩)).val := by
  rw [h.ranked]
  have lt : k.val < (((positions F x).sort).map Fin.val).length := by
    rw [List.length_map,Finset.length_sort]
    exact k.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,
    List.getElem_map]
  change _ = (finProdFinEquiv (finProdFinEquiv.symm
    (((positions F x).orderIsoOfFin rfl) k).val)).val
  rw [Equiv.apply_symm_apply]
  rfl

omit h in
private theorem rotate_value {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    simp only [coe_finRotate,Fin.ext_iff,Fin.val_last]
    split_ifs <;> omega

theorem next_eq (i : Occ M) :
    nextPosition t (finProdFinEquiv i).val =
      (finProdFinEquiv ((cycle F).next i)).val := by
  obtain ⟨⟨x,k⟩,rfl⟩ := (enumerate F).surjective i
  have len : (ranks t x.val).length = (positions F x).card := by
    rw [h.ranked,List.length_map,Finset.length_sort]
  have lt : k.val < (ranks t x.val).length := by rw [len]; exact k.isLt
  have idx : (ranks t x.val).idxOf (finProdFinEquiv (enumerate F ⟨x,k⟩)).val = k.val := by
    rw [← h.atRank x k,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (ranks_sorted _ _).nodup.idxOf_getElem _ lt
  simp only [nextPosition,h.entry,var_enumerate,cycle,rotate_enumerate,idx,len]
  rw [← rotate_value,h.atRank]

end Represents
end DSA.Hardness.Wire
