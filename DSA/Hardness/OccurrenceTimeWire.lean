/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceTime
public import DSA.Hardness.ClauseTimeRank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Recovering an actual occurrence from a rotation

The query starts with a flat clause position. It selects the list
of positions carrying the same variable, rotates the rank within
that list, and looks up the returned rank in the original list.
-/

namespace DSA.Hardness.Expansion
open Triples Triples.ClauseInput Triples.Occurrence
open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

def wire (u : List (ℕ × Bool)) (k p : ℕ) : ℕ × ℕ :=
  let v := (u.getD k (0,false)).1
  let L := ranks u v
  let target := natRotation (L.length,L.idxOf k,p)
  (L.getD target.1 0,target.2)

theorem wire_time_of {α : Type} {enc : α ↪ List Bool}
    {u : α → List (ℕ × Bool)} {k p : α → ℕ}
    (hu : ComputableInPolyTime u enc (encList encAnswer))
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x => wire (u x) (k x) (p x)) enc (encProd encUnary encUnary) := by
  have v := (listGetDWithInput hu hk (0,false)).fst'
  have L := poly_ranks.comp (hu.prod v)
  have target := natRotation_time_of L.length_list' (idxOfWithInput L hk) hp
  exact (listGetDWithInput L target.fst' 0).prod target.snd'

theorem wire_time :
    ComputableInPolyTime (fun z : List (ℕ × Bool) × ℕ × ℕ => wire z.1 z.2.1 z.2.2)
      (encProd (encList encAnswer) (encProd encUnary encUnary))
      (encProd encUnary encUnary) := by
  have q := snd (encList encAnswer) (encProd encUnary encUnary)
  exact wire_time_of (fst _ _) q.fst' q.snd'

theorem wire_eq (φ : CNF ℕ) (i : Occ (clauses φ)) (p : Fin degree) :
    wire (table φ) (point i).val p.val =
      ((point ((graph (formula φ)).wire (i,p)).1).val,
        ((graph (formula φ)).wire (i,p)).2.val) := by
  let F := formula φ
  let v := F.var i
  let j : Fiber F v := ⟨i,rfl⟩
  let target := (graph F).rot v (j,p)
  have read : (table φ).getD (point i).val (0,false) = (v.val,F.want i) := table_eq φ i
  have rank : (ranks (table φ) v.val).idxOf (point i).val =
      ((Sequence.order F v).symm j).val := ranks_idxOf φ v j
  simp only [wire,read]
  rw [ranks_length φ v,rank,graph_eq F v j p]
  exact Prod.ext (ranks_get φ v target.1) rfl

end DSA.Hardness.Expansion
