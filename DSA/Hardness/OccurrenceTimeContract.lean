/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The table algorithm and its complexity certificates adapt the pinned
CslibFrontier MultiTape/Complexity/PolyTime/RotationMap modules.
-/
module
public import DSA.Hardness.OccurrenceTimeBuild
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

@[expose] public section

/-!
# Running the quotient and remainder contraction

A fixed label combines a row number and two ports of the base graph.
The input size and the vertex number are both in unary.
-/

namespace DSA.Hardness.Expansion.TowerTable
open Turing.MultiTapeTM

variable {D : Type} {b : ℕ}

/-- Contract occupied rows to slots over `size` vertices; unoccupied slots are self-loops. -/
def contract (hb : 0 < b) (table : TowerTable D) (size : ℕ)
    (p : ℕ × (Fin b × (D × D))) : ℕ × (Fin b × (D × D)) :=
  let (vertex, slot, edge) := p
  let index := vertex + size * slot.val
  if index < table.length then
    let (targetVertex, targetEdge) := table.lookup index edge
    (targetVertex % size, (⟨(targetVertex / size) % b, Nat.mod_lt _ hb⟩, targetEdge))
  else p

variable [Fintype D]

/-- Slot contraction charges its runtime size, table lookup, division and both returned labels. -/
@[fun_prop]
theorem polytime_contract (hb : 0 < b) (label : D ↪ List Bool)
    (slot : (Fin b × (D × D)) ↪ List Bool) :
    ComputableInPolyTime
      (fun p : TowerTable D × (ℕ × (ℕ × (Fin b × (D × D)))) =>
        contract hb p.1 p.2.1 p.2.2)
      (encProd (encoding label) (encProd encUnary (encProd encUnary slot)))
      (encProd encUnary slot) := by
  have htable := ComputableInPolyTime.fst (encoding label) (encProd encUnary (encProd encUnary slot))
  have hrest := ComputableInPolyTime.snd (encoding label) (encProd encUnary (encProd encUnary slot))
  have hsize := hrest.fst'
  have hvertex := hrest.snd'.fst'
  have hlabel := hrest.snd'.snd'
  have hdecoded := (ComputableInPolyTime.of_finite
    (encIn := slot) (encOut := encProd encUnary (encProd label label))
    fun edge : Fin b × (D × D) => (edge.1.val, edge.2)).comp hlabel
  have hindex := ComputableInPolyTime.unary_add.comp
    (hvertex.prod (ComputableInPolyTime.unary_mul.comp (hsize.prod hdecoded.fst')))
  have htarget := (polytime_lookup label).comp (htable.prod (hindex.prod hdecoded.snd'))
  have hslot := (ComputableInPolyTime.unary_finMod hb (encFinEnum (Fin b))).comp
    (ComputableInPolyTime.unary_div.comp (htarget.fst'.prod hsize))
  have hencode : ComputableInPolyTime (id : (Fin b × (D × D)) → _)
      (encProd (encFinEnum (Fin b)) (encProd label label)) slot := .of_finite _
  have hresult := (ComputableInPolyTime.unary_mod.comp (htarget.fst'.prod hsize)).prod
    (hencode.comp (hslot.prod htarget.snd'))
  exact (ComputableInPolyTime.unary_lt.comp (hindex.prod
    ((ComputableInPolyTime.length_list (encPi (encProd encUnary (encProd label label)))).comp
      htable))).ite_decide hresult (hvertex.prod hlabel)

end DSA.Hardness.Expansion.TowerTable
