/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FixedTimeArray
public import DSA.Hardness.WireTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Bit complexity of the array printers

The side, block unit, calendar end time and job fields are unary here.
The common conversion to a list of binary triples can be applied once
after assembling the entire instance.
-/

namespace DSA.Hardness.Wire.Array
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {u a T : α → ℕ} {l : α → List Job}

@[fun_prop]
theorem poly_blocks (hu : ComputableInPolyTime u e encUnary) :
    ComputableInPolyTime (fun x => blocks (u x)) e (encList (encProd encUnary encUnary)) :=
  poly_product (range.comp (unary_mul' (const 2) hu)) (range.comp hu)

@[fun_prop]
theorem poly_cells (hu : ComputableInPolyTime u e encUnary) :
    ComputableInPolyTime (fun x => cells (u x)) e (encList (encProd encUnary encUnary)) :=
  poly_product (range.comp (unary_mul' (const 2) hu)) (range.comp (unary_mul' (const 2) hu))

@[fun_prop]
theorem poly_core (hu : ComputableInPolyTime u e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => core (u x) (a x) (l x)) e (encList encJob) := by
  polytime [core]

@[fun_prop]
theorem poly_border (hu : ComputableInPolyTime u e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hT : ComputableInPolyTime T e encUnary)
    (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => border (u x) (a x) (T x) (l x)) e (encList encJob) := by
  polytime [border]

@[fun_prop]
theorem poly_three (hu : ComputableInPolyTime u e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => three (u x) (T x) (l x)) e (encList encJob) := by
  have pairs := poly_product (poly_cells hu) (const (encOut := encList encUnary) [5,6])
  polytime [three]

@[fun_prop]
theorem poly_six (hu : ComputableInPolyTime u e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => six (u x) (T x) (l x)) e (encList encJob) := by
  have roots : ComputableInPolyTime (fun x => (blocks (u x)).map (fun _ => (0,1,24,true)))
      e (encList encItem) := by
    apply mapWithInput (poly_blocks hu)
    exact const _
  exact poly_border hu (const 12) (unary_add' (const 1) hT)
    (poly_core hu (const 12) (poly_join (const 0) hT roots hl))

end DSA.Hardness.Wire.Array
