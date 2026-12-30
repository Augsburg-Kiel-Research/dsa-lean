/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
import all CslibFrontier.Computability.PCP.ReedSolomonLeafRequests

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

namespace ReedSolomonLeafRequestPlan

/-- Assemble the point/value pairs from replies in request order. Each value is padded
or truncated to the field width. Index zero and missing replies supply zero. -/
def assemble (p : ReedSolomonLeafRequestPlan) (replies : List (List Bool)) :
    List (List Bool × List Bool) :=
  p.rows.map fun row =>
    (row.point, BitString.listRow p.width 0 (([] :: replies).getD row.replyIndex []))

/-- Reading against fixed replies is equivalent to assembly from the collected reply list. -/
theorem run_read_eq_assemble (p : ReedSolomonLeafRequestPlan)
    (reply : Bool × List Bool → List Bool) :
    p.read.run (fun request => pure (reply request)) =
      pure (p.assemble (p.requests.map reply)) := by
  simp only [run_read, assemble, BitString.listRow_zero]

/-- Assembling the supplied word replies at their row positions takes polynomial time. -/
theorem computableInPolyTime_assemble :
    ComputableInPolyTime (Function.uncurry assemble)
      (encProd enc (encList encBits)) (encList (encProd encBits encBits)) :=
  polyTime_assemble

/-- A compiled path checks at most 64 evaluation rows, even for arbitrary frame words. -/
theorem length_rows_ofPathFrames_le (width : ℕ) (table : List (List (List Bool)))
    (frames : List ReedSolomonPathFrame) (terminal : List (List Bool)) :
    (ofPathFrames width table frames terminal).rows.length ≤ 64 := by
  simpa only [ofPathFrames, ofSourceRows, List.length_map] using
    length_reedSolomonLeafPointWords_le width terminal

end ReedSolomonLeafRequestPlan

end Cslib.PCP
