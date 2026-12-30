/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Logics.Propositional.CNF.Gadgets
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import CslibFrontier.Logics.Propositional.CNF.Vars
import Mathlib.Data.List.Basic

public section

namespace Cslib.Logic.PL.CNF

variable {V W I : Type*}

/-- Each site contributes exactly its own number of false clauses. -/
theorem countUnsat_glue (sites : List I) (gadget : I → CNF (V ⊕ W)) (σ : V ⊕ (I × W) → Bool) :
    (glue sites gadget).countUnsat σ = (sites.map fun i =>
      (gadget i).countUnsat (Sum.elim (fun v => σ (.inl v)) (fun w => σ (.inr (i, w))))).sum := by
  rw [glue, countUnsat, List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change ((gadget i).relabel (Sum.map id fun w => (i, w))).countUnsat σ = _
  rw [countUnsat_relabel]
  congr 1
  funext x
  cases x <;> rfl

end Cslib.Logic.PL.CNF
