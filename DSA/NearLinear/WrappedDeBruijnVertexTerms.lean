/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.WrappedDeBruijnVertexTerms
public import DSA.NearLinear.BinaryTernaryConstraint

/-!
# Factor bounds for vertex constraints
-/

public section

namespace Cslib.PCP

open BinaryField

/-- Every factor is an answer slot. The sum of the three indicator degrees bounds the
number of factors in each emitted term. -/
theorem factors_of_mem_wrappedDeBruijnVertexTerms {clockTail modulusTail packed : List Bool}
    {order : ℕ} {alphabet : List (List Bool)} {accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    {term : PolynomialTerm}
    (hterm : term ∈ wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet packed
      accepts) :
    term.factors.length ≤ 3 * (alphabet.length - 1) ∧ ∀ j ∈ term.factors, j < 18 := by
  unfold wrappedDeBruijnVertexTerms at hterm
  cases hlayer : wrappedDeBruijnLayerIndex? clockTail order packed with
  | none => simp [hlayer] at hterm
  | some layer =>
    simp only [hlayer, Option.elim_some] at hterm
    obtain ⟨hlen, hslots⟩ := factors_of_mem_ternaryPredicateTerms hterm
    refine ⟨hlen, fun j hj => ?_⟩
    obtain ⟨slot, rfl⟩ := hslots j hj
    exact wrappedDeBruijnLocalQueryIndices_lt _ _ _ _ slot

end Cslib.PCP
