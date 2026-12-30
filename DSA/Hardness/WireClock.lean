/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireCalendar
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encJob := encProd encUnary (encProd encUnary encUnary)
abbrev encItem := encProd encUnary (encProd encUnary (encProd encUnary encBool))
abbrev encPulse := encProd encUnary (encProd encBool (encProd encUnary encUnary))
abbrev encLine := encList encPulse

variable {α : Type} {e : α ↪ List Bool} {w : α → List Pulse} {i : α → ℕ}

namespace Pulse

@[fun_prop]
theorem poly_atStep (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => atStep (w x) (i x)) e encPulse :=
  listGetDWithInput hw hi _

@[fun_prop]
theorem poly_fires (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => fires (w x) (i x)) e encBool :=
  (poly_atStep hw hi).snd'.fst'

@[fun_prop]
theorem poly_time (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => time (w x) (i x)) e encUnary := by
  apply unary_sum.comp
  apply listTabulate hi
  exact (poly_atStep (hw.comp (fst _ _)) (snd _ _)).fst'

@[fun_prop]
theorem poly_born (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => born (w x) (i x)) e encUnary :=
  unary_add' (poly_time hw hi) (poly_atStep hw hi).snd'.snd'.fst'

@[fun_prop]
theorem poly_future (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => future (w x) (i x)) e (encList encUnary) := by
  polytime [future]

@[fun_prop]
theorem poly_stop (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => stop (w x) (i x)) e encUnary := by
  polytime [stop]

@[fun_prop]
theorem poly_emit (hw : ComputableInPolyTime w e encLine)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => emit (w x) (i x)) e encJob :=
  (poly_born hw hi).prod ((poly_stop hw hi).prod (poly_atStep hw hi).snd'.snd'.snd')

end Pulse

end DSA.Hardness.Wire
