/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FrontTime
public import DSA.Hardness.WireClock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Bit programs for printing the head and extending the list once

The two fixed instruction lists need no input tape. Only the time,
the unit and the previous list vary with the input.
-/

namespace DSA.Hardness.Wire.Front
open Turing.MultiTapeTM ComputableInPolyTime
open Spacing.Division (Kind)

abbrev tape := encProd encUnary (encProd encUnary (encList encItem))

variable {α : Type} {e : α ↪ List Bool} {h a t i : α → ℕ} {u : α → Item}

@[fun_prop]
theorem poly_release (k : Kind)
    (hh : ComputableInPolyTime h e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => releaseAt (h x) (i x) k) e encUnary := by
  cases k <;> polytime [releaseAt]

@[fun_prop]
theorem poly_entry (k : Kind) (hh : ComputableInPolyTime h e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => entry (h x) (a x) (i x) k) e encItem := by
  have stop := poly_release k hh hi
  polytime [entry]

@[fun_prop]
theorem poly_start (hh : ComputableInPolyTime h e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => start (h x) (a x)) e (encList encItem) := by
  unfold start
  refine (listAppend encItem).comp (ComputableInPolyTime.prod ?_
    ((listAppend encItem).comp (ComputableInPolyTime.prod ?_ ?_)))
  · polytime [root]
  · polytime [due]
  · simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    apply flatMapWithInput (range.comp hh)
    apply mapConst
    intro k _
    exact poly_entry k (hh.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _)

@[fun_prop]
theorem poly_old (ht : ComputableInPolyTime t e encUnary)
    (hu : ComputableInPolyTime u e encItem) :
    ComputableInPolyTime (fun x => old (t x) (u x)) e encItem := by
  polytime [old]

@[fun_prop]
theorem poly_child (k : Prefix.Piece) (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hu : ComputableInPolyTime u e encItem) :
    ComputableInPolyTime (fun x => child (t x) (a x) (u x) k) e encItem := by
  unfold child
  by_cases hk : k.val = .last <;> simp only [hk,ite_true,ite_false] <;> polytime

@[fun_prop]
theorem poly_grow {l : α → List Item} (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hl : ComputableInPolyTime l e (encList encItem)) :
    ComputableInPolyTime (fun x => grow (t x) (a x) (l x)) e (encList encItem) := by
  have act : ComputableInPolyTime (fun x => (l x).filter (active (t x)))
      e (encList encItem) := by
    apply filterWithInput hl
    polytime [active]
  unfold grow
  refine (listAppend encItem).comp (ComputableInPolyTime.prod ?_ ?_)
  · apply mapWithInput hl
    exact poly_old (ht.comp (fst _ _)) (snd _ _)
  · simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    apply flatMapWithInput act
    apply mapConst
    intro k _
    exact poly_child k (ht.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _)

theorem poly_initial :
    ComputableInPolyTime (fun p : ℕ × ℕ => initial p.1 p.2)
      (encProd encUnary encUnary) tape := by
  polytime [initial]

theorem poly_step : ComputableInPolyTime step tape tape := by
  have t := fst encUnary (encProd encUnary (encList encItem))
  have s := snd encUnary (encProd encUnary (encList encItem))
  have a := (unary_div_const 3).comp s.fst'
  exact (unary_add' t (const 8)).prod (a.prod (poly_grow t a s.snd'))

end DSA.Hardness.Wire.Front
