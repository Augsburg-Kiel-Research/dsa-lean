/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.Encoded.ThreeSAT
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.UnsatVal
import CslibFrontier.Tactic.PolyTime

public section

namespace Cslib.PCP.Encoded.Graph

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- A lower bound on the falsified-clause fraction is preserved up to a factor of three
by compaction and the encoded constraint-graph construction. -/
theorem le_unsatVal_ofCompactCNF {V : Type} [DecidableEq V] (φ : CNF V) {ε : ℝ}
    (h : ∀ τ : V → Bool, ε ≤ (φ.countUnsat τ : ℝ) / φ.length) :
    ε / 3 ≤ ((ofCompactCNF φ).toGraph id).unsatVal := by
  rw [ofCompactCNF, unsatVal_ofCNF]
  apply ConstraintGraph.le_unsatVal_ofCNF
  intro τ
  rw [CNF.length_compact, CNF.compact, CNF.countUnsat_relabel]
  exact h (τ ∘ φ.vars.idxOf)

end Cslib.PCP.Encoded.Graph
