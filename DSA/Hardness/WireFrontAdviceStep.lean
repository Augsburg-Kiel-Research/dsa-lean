/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFrontAdvice
public import DSA.Hardness.FrontTimeStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Computing a prefix with addresses

Products with the fixed lists of kinds and pieces use the corresponding
offsets as constants. The list filter examines only the job record.
-/

namespace DSA.Hardness.Wire.Front.Placed
open Turing.MultiTapeTM ComputableInPolyTime
open Spacing.Division (offset)

abbrev encRow := encProd encItem encUnary
abbrev tape := encProd encUnary (encProd encUnary (encList encRow))

variable {α : Type} {e : α ↪ List Bool} {h a t : α → ℕ}

@[fun_prop]
theorem poly_start (hh : ComputableInPolyTime h e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => start (h x) (a x)) e (encList encRow) := by
  unfold start
  refine (listAppend encRow).comp (ComputableInPolyTime.prod ?_
    ((listAppend encRow).comp (ComputableInPolyTime.prod ?_ ?_)))
  · polytime [root]
  · polytime [due]
  · simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    apply flatMapWithInput (range.comp hh)
    apply mapConst
    intro k _
    have hi := snd e encUnary
    have hu := ha.comp (fst e encUnary)
    exact (poly_entry k (hh.comp (fst e encUnary)) hu hi).prod
      (unary_mul' (unary_add' (unary_mul' (const 14) hi) (const (offset k))) hu)

@[fun_prop]
theorem poly_grow {l : α → List Row} (ht : ComputableInPolyTime t e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hl : ComputableInPolyTime l e (encList encRow)) :
    ComputableInPolyTime (fun x => grow (t x) (a x) (l x)) e (encList encRow) := by
  have act : ComputableInPolyTime (fun x => (l x).filter (active (t x) ∘ Prod.fst))
      e (encList encRow) := by
    apply filterWithInput hl
    simp only [Function.comp_def]
    polytime [active]
  have hu := ha.comp (fst e encRow)
  have hv := ht.comp (fst e encRow)
  have p := snd e encRow
  unfold grow
  refine (listAppend encRow).comp (ComputableInPolyTime.prod ?_ ?_)
  · apply mapWithInput hl
    exact (poly_old hv p.fst').prod p.snd'
  · simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    apply flatMapWithInput act
    apply mapConst
    intro k _
    exact (poly_child k hv hu p.fst').prod (unary_add' p.snd' (unary_mul' (const (offset k.val)) hu))

theorem poly_initial :
    ComputableInPolyTime (fun p : ℕ × ℕ => initial p.1 p.2)
      (encProd encUnary encUnary) tape := by
  have h := fst encUnary encUnary
  have a := snd encUnary encUnary
  exact (unary_mul' (const 5) h).prod (a.prod (poly_start h a))

theorem poly_step : ComputableInPolyTime step tape tape := by
  have t := fst encUnary (encProd encUnary (encList encRow))
  have s := snd encUnary (encProd encUnary (encList encRow))
  have a := (unary_div_const 3).comp s.fst'
  exact (unary_add' t (const 8)).prod (a.prod (poly_grow t a s.snd'))

end DSA.Hardness.Wire.Front.Placed
