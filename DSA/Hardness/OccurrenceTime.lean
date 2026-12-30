/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceTimeProgram
public import DSA.Hardness.Expansion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Polynomial-time rotation of the occurrence graph

The input contains the number of copies of the variable, a rank
among them, and a port. The output supplies both the neighboring
rank and the return port. Unary counts are appropriate here because
the copies are explicitly listed in the input formula.
-/

namespace DSA.Hardness.Expansion
open Cslib Turing.MultiTapeTM

local instance prime : Fact (Nat.Prime 257) := ⟨by norm_num⟩

def rotation : ℕ × ℕ × Fin degree → ℕ × Fin degree :=
  towerRotation (base (ZMod 257)) (baseName _ fieldIndex) (basePorts _) pairIndex sequence.radix

theorem rotation_time (label : Fin degree ↪ List Bool) :
    ComputableInPolyTime rotation
      (encProd encUnary (encProd encUnary label)) (encProd encUnary label) :=
  towerRotation_time (base (ZMod 257)) (baseName _ fieldIndex) (basePorts _) pairIndex
    sequence.radix label

theorem rotation_eq {n : ℕ} {V : Type} (e : Fin n ≃ V) (x : V) (p : Fin degree) :
    rotation (n,(e.symm x).val,p) =
      ((e.symm (sequence.rotate e (x,p)).1).val,(sequence.rotate e (x,p)).2) :=
  towerRotation_eq (base (ZMod 257)) (baseName _ fieldIndex) (basePorts _) pairIndex
    sequence (fun _ _ => rfl) e x p

theorem degree_pos : 0 < degree := by decide

def natRotation (arg : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let p : Fin degree := ⟨arg.2.2 % degree, Nat.mod_lt _ degree_pos⟩
  let t := rotation (arg.1,arg.2.1,p)
  (t.1,t.2.val)

theorem natRotation_time :
    ComputableInPolyTime natRotation
      (encProd encUnary (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
  let label := encFinite (Fin degree)
  have size := ComputableInPolyTime.fst encUnary (encProd encUnary encUnary)
  have rest := ComputableInPolyTime.snd encUnary (encProd encUnary encUnary)
  have input := (ComputableInPolyTime.unary_finMod degree_pos label).comp rest.snd'
  have run := (rotation_time label).comp (size.prod (rest.fst'.prod input))
  have decode : ComputableInPolyTime Fin.val label encUnary := .of_finite _
  exact run.fst'.prod (decode.comp run.snd')

theorem natRotation_time_of {α : Type} {enc : α ↪ List Bool} {n i p : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) :
    ComputableInPolyTime (fun x => natRotation (n x,i x,p x)) enc (encProd encUnary encUnary) :=
  natRotation_time.comp (hn.prod (hi.prod hp))

theorem natRotation_eq {n : ℕ} {V : Type} (e : Fin n ≃ V) (x : V) (p : Fin degree) :
    natRotation (n,(e.symm x).val,p.val) =
      ((e.symm (sequence.rotate e (x,p)).1).val,(sequence.rotate e (x,p)).2.val) := by
  have ep : (⟨p.val % degree,Nat.mod_lt _ degree_pos⟩ : Fin degree) = p :=
    Fin.ext (Nat.mod_eq_of_lt p.isLt)
  simp only [natRotation,ep,rotation_eq]

open Triples Triples.Occurrence Triples.OccurrenceOrder in
theorem graph_eq {M V : ℕ} (F : Formula M V) (x : Fin V) (i : Fiber F x) (p : Fin degree) :
    natRotation ((positions F x).card,((Sequence.order F x).symm i).val,p.val) =
      (((Sequence.order F x).symm ((graph F).rot x (i,p)).1).val,
        ((graph F).rot x (i,p)).2.val) :=
  natRotation_eq (Sequence.order F x) i p

end DSA.Hardness.Expansion
