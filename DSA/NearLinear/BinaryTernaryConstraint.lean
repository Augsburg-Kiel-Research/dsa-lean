/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.BinaryTernaryConstraint
public import DSA.NearLinear.BinaryFieldAddressTerms
import all CslibFrontier.Computability.PCP.BinaryTernaryConstraint

/-!
# Factor bounds for the ternary constraint
-/

public section

namespace Cslib.PCP

open BinaryField

/-- Each emitted term uses only the three supplied slots, with at most one less than the
alphabet size many factors from each slot's indicator. -/
theorem factors_of_mem_ternaryPredicateTerms {tail : List Bool} {alphabet : List (List Bool)}
    {slots : Fin 3 → ℕ} {rejecting : List (Fin 3 → ℕ)} {term : PolynomialTerm}
    (hterm : term ∈ ternaryPredicateTerms tail alphabet slots rejecting) :
    term.factors.length ≤ 3 * (alphabet.length - 1) ∧
      ∀ j ∈ term.factors, j ∈ Set.range slots := by
  simp only [ternaryPredicateTerms, ternaryIndicatorTerms, mulTerms, List.mem_flatMap,
    List.mem_map] at hterm
  obtain ⟨symbols, _, _, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩ := hterm
  obtain ⟨da, hda, hfa⟩ := factors_of_mem_indicatorTerms ha
  obtain ⟨db, hdb, hfb⟩ := factors_of_mem_indicatorTerms hb
  obtain ⟨dc, hdc, hfc⟩ := factors_of_mem_indicatorTerms hc
  change (a.factors ++ b.factors ++ c.factors).length ≤ _ ∧
    ∀ j ∈ a.factors ++ b.factors ++ c.factors, j ∈ Set.range slots
  rw [hfa, hfb, hfc]
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · intro j hj
    simp only [List.mem_append, List.mem_replicate] at hj
    rcases hj with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

end Cslib.PCP
