/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlacedHalves
public import DSA.Hardness.WireFrontAdviceProgram
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial-time assembly of the bisection certificate

The suffix printer supplies its own job addresses in half-units. The
remaining operations are printing the prefix, doubling its coordinates,
extending terminal blue jobs, and translating all suffix times.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {v : α → List (Job × ℕ)}

@[fun_prop]
theorem poly_joinHalves {h w : α → ℕ} {u : α → List (Item × ℕ)}
    (hh : ComputableInPolyTime h e encUnary)
    (hw : ComputableInPolyTime w e encUnary)
    (hu : ComputableInPolyTime u e (encList (encProd encItem encUnary)))
    (hv : ComputableInPolyTime v e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => joinHalves (h x) (w x) (u x) (v x)) e
      (encList (encProd encJob encUnary)) := by
  polytime [joinHalves,doubleJob,extendBlue,shift]

open Triples.Basic

def joinHalvesBasic (M T : ℕ) (s : List (Job × ℕ)) :=
  joinHalves (endSlot M) T (frontAdvice (roots M) (depth M-start M) (unitHeight M)) s

@[fun_prop]
theorem poly_joinHalvesBasic {M T : α → ℕ}
    (hM : ComputableInPolyTime M e encUnary)
    (hT : ComputableInPolyTime T e encUnary)
    (hv : ComputableInPolyTime v e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => joinHalvesBasic (M x) (T x) (v x)) e
      (encList (encProd encJob encUnary)) :=
  poly_joinHalves (poly_endSlot.comp hM) hT (poly_frontAdvice_basic.comp hM) hv

end DSA.Hardness.Wire
