/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.BinaryAlphabetConstraint
public import DSA.NearLinear.BinaryFieldPolynomial
import all CslibFrontier.Computability.PCP.BinaryAlphabetConstraint
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation

/-!
# Factor bounds for the alphabet constraint
-/

public section

namespace Cslib.PCP

open BinaryField

/-- Each term of the alphabet test is a power of the designated variable, of degree at most
the alphabet length. -/
theorem factors_of_mem_alphabetMembershipTerms {tail : List Bool} {alphabet : List (List Bool)}
    {index : ℕ} {term : PolynomialTerm}
    (hterm : term ∈ alphabetMembershipTerms tail alphabet index) :
    ∃ degree ≤ alphabet.length, term.factors = List.replicate degree index := by
  obtain ⟨d, hd, hfac⟩ := PolynomialTerm.factors_of_mem_ofCoefficients hterm
  rw [length_nodalWords] at hd
  exact ⟨d, Nat.le_of_lt_succ hd, hfac⟩

end Cslib.PCP
