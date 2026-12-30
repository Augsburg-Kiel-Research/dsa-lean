/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ClauseTimeTable
public import DSA.Hardness.ExpansionFamily
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Grouping table entries by variable

Filtering the consecutive position numbers already gives the order
used in each occurrence graph. Both conversions between ranks and
literal positions use this same list.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime
open Occurrence (Fiber point)
open OccurrenceOrder (positions)
open Expansion.Sequence (order)

def ranks (u : List (ℕ × Bool)) (x : ℕ) :=
  (List.range u.length).filter (fun k => decide ((u.getD k (0,false)).1 = x))

theorem poly_ranks :
    ComputableInPolyTime (fun z : List (ℕ × Bool) × ℕ => ranks z.1 z.2)
      (encProd (encList encAnswer) encUnary) (encList encUnary) := by
  let e := encProd (encList encAnswer) encUnary
  have table := fst (encList encAnswer) encUnary
  have q := fst e encUnary
  have key := listGetDWithInput q.fst' (snd e encUnary) (0,false)
  exact filterWithInput (range.comp ((length_list encAnswer).comp table))
    (decide_eq' key.fst' q.snd')

theorem ranks_sorted (u : List (ℕ × Bool)) (x : ℕ) : (ranks u x).SortedLT :=
  (List.pairwise_lt_range.filter _).sortedLT

variable (φ : CNF ℕ) (x : Fin (nvars φ))

theorem ranks_eq :
    ranks (table φ) x.val = ((positions (formula φ) x).sort).map Fin.val := by
  apply (ranks_sorted _ _).eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact (positions (formula φ) x).sortedLT_sort.pairwise
  · intro j
    rw [ranks,List.mem_filter,List.mem_range,table_length,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨le,h⟩
      let k : Fin (clauses φ*3) := ⟨j,le⟩
      refine ⟨k, (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      apply Fin.ext
      change ((table φ).getD k.val (0,false)).1 = x.val at h
      rw [table_read,flatQuery_eq] at h
      exact h
    · rintro ⟨k,hk,rfl⟩
      have := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hk)).2
      rw [table_read,flatQuery_eq,this]
      exact ⟨k.isLt,rfl⟩

theorem ranks_length :
    (ranks (table φ) x.val).length = (positions (formula φ) x).card := by
  rw [ranks_eq,List.length_map,Finset.length_sort]

theorem ranks_get (i : Fiber (formula φ) x) :
    (ranks (table φ) x.val).getD ((order (formula φ) x).symm i).val 0 =
      (point i.val).val := by
  obtain ⟨k,rfl⟩ := (order (formula φ) x).surjective i
  rw [Equiv.symm_apply_apply]
  have lt : k.val < (ranks (table φ) x.val).length := by rw [ranks_length]; exact k.isLt
  rw [ranks_eq] at lt ⊢
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,
    List.getElem_map]
  change _ = (finProdFinEquiv (finProdFinEquiv.symm
    (((positions (formula φ) x).orderIsoOfFin rfl) k).val)).val
  rw [Equiv.apply_symm_apply]
  rfl

theorem ranks_idxOf (i : Fiber (formula φ) x) :
    (ranks (table φ) x.val).idxOf (point i.val).val = ((order (formula φ) x).symm i).val := by
  have lt : ((order (formula φ) x).symm i).val < (ranks (table φ) x.val).length := by
    rw [ranks_length]
    exact Fin.isLt _
  rw [← ranks_get φ x i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,
    Option.getD_some]
  exact (ranks_sorted _ _).nodup.idxOf_getElem _ lt

end DSA.Hardness.Triples.ClauseInput
