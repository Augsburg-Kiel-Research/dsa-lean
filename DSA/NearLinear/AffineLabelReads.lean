/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.AffineLabelReads
import all CslibFrontier.Computability.PCP.AffineLabelReads
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.PolyTime

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM ComputableInPolyTime

namespace AffineLabelSlot

/-- Computing one affine address takes polynomial time in the supplied words. -/
@[fun_prop] theorem computableInPolyTime_address {α : Type} {input : α ↪ List Bool}
    {slot : α → AffineLabelSlot} {tail point : α → List Bool}
    (hslot : ComputableInPolyTime slot input enc)
    (htail : ComputableInPolyTime tail input encBits)
    (hpoint : ComputableInPolyTime point input encBits) :
    ComputableInPolyTime (fun a => (slot a).address (tail a) (point a)) input encBits := by
  unfold address
  have := BinaryField.computableInPolyTime_modBits
  have := BinaryField.computableInPolyTime_modMulBits
  fun_prop

end AffineLabelSlot

/-- Each label request is determined by its slot and the supplied point. -/
theorem queriesSatisfy_readAffineLabels {Op : Type} (channel : Op)
    (slots : List AffineLabelSlot) (modulusTail point : List Bool)
    {allowed : Op × List Bool → Prop}
    (h : ∀ slot ∈ slots, allowed (channel, slot.address modulusTail point)) :
    (readAffineLabels channel slots modulusTail point).QueriesSatisfy allowed := by
  unfold readAffineLabels
  refine OracleComp.QueriesSatisfy.mapM fun address ha => ?_
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp ha
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (ProbOracleComp.QueriesSatisfy.query (h slot hs))

end Cslib.PCP
