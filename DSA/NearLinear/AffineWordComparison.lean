/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.AffineWordComparison
import all CslibFrontier.Computability.PCP.AffineWordComparison
public import DSA.NearLinear.AffineLabelReads

public section

namespace Cslib.PCP

open BinaryField BitString Module Probability Turing.MultiTapeTM

namespace AffineWordComparison

/-- Evaluate the constraint at the supplied labels and compare it with the supplied word.
The labels follow slot order and the evaluation point is the final variable. -/
def agrees (p : AffineWordComparison) (labels : List (List Bool))
    (comparison : List Bool) : Bool :=
  evalPolynomialWords p.table p.terms (labels ++ [p.point]) ==
    listRow p.table.length 0 comparison

/-- The equality tested by the affine comparison on the supplied words. -/
theorem agrees_eq (p : AffineWordComparison) (labels : List (List Bool))
    (comparison : List Bool) :
    p.agrees labels comparison =
      (evalPolynomialWords p.table p.terms (labels ++ [p.point]) ==
        listRow p.table.length 0 comparison) := by
  rw [agrees]

/-- The affine comparison queries one address per slot and the comparison word at the point. -/
theorem queriesSatisfy_check {Op : Type} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) {allowed : Op × List Bool → Prop}
    (hlabel : ∀ slot ∈ p.slots, allowed (labelChannel, slot.address p.modulusTail p.point))
    (hpoint : allowed (comparisonChannel, p.point)) :
    (p.check labelChannel comparisonChannel).QueriesSatisfy allowed := by
  unfold check
  refine (queriesSatisfy_readAffineLabels labelChannel p.slots p.modulusTail p.point hlabel).bind
    fun _ => ?_
  simp only [OracleComp.queriesSatisfy_map_iff]
  exact ProbOracleComp.QueriesSatisfy.query hpoint

/-- With fixed replies the comparison evaluates the constraint on the capped labels
and comparison word. This law needs no field or multiplication-table hypothesis. -/
theorem run_check_eq_pure {Op : Type} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) (reply : Op × List Bool → List Bool) :
    (p.check labelChannel comparisonChannel).run (fun q => pure (reply q)) =
      pure (p.agrees (p.slots.map fun slot =>
        (reply (labelChannel, slot.address p.modulusTail p.point)).take p.modulusTail.length)
        ((reply (comparisonChannel, p.point)).take p.table.length)) := by
  simp only [check, ProbOracleComp.run_bind, run_readAffineLabels, pure_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]
  rfl

/-- Truncating every reply at the modulus width preserves the comparison when the table is
no wider than the modulus. -/
theorem run_check_take {Op : Type} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) (hwidth : p.table.length ≤ p.modulusTail.length)
    (reply : Op × List Bool → List Bool) :
    (p.check labelChannel comparisonChannel).run
      (fun q => pure ((reply q).take p.modulusTail.length)) =
    (p.check labelChannel comparisonChannel).run (fun q => pure (reply q)) := by
  simp only [run_check_eq_pure, List.take_take, min_self, min_eq_left hwidth]

end AffineWordComparison

end Cslib.PCP
