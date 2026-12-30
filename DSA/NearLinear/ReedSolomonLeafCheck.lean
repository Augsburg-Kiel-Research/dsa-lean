/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
public import DSA.NearLinear.ReedSolomonLeafRequests
import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck

public section

namespace Cslib.PCP

open Probability

/-- With fixed replies the leaf oracle checker evaluates the explicitly assembled word. -/
theorem run_reedSolomonLeafOracleCheck_eq_assemble (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (reply : Bool × List Bool → List Bool) :
    (reedSolomonLeafOracleCheck tab plan).run (fun q => pure (reply q)) =
      pure (reedSolomonLeafCheck tab plan.width (plan.assemble (plan.requests.map reply))) := by
  simp only [reedSolomonLeafOracleCheck, ProbOracleComp.run_map, plan.run_read_eq_assemble,
    map_pure]

end Cslib.PCP
