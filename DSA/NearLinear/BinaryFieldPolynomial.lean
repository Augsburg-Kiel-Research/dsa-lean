/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial

/-!
# Factors of univariate binary field terms
-/

public section

namespace Cslib.BinaryField

/-- Each emitted factor list repeats the designated index once per degree. -/
theorem PolynomialTerm.factors_of_mem_ofCoefficients {index : ℕ}
    {coefficients : List (List Bool)} {term : PolynomialTerm}
    (hterm : term ∈ PolynomialTerm.ofCoefficients index coefficients) :
    ∃ degree < coefficients.length, term.factors = List.replicate degree index := by
  obtain ⟨⟨word, degree⟩, hdeg, rfl⟩ := List.mem_map.mp hterm
  exact ⟨degree, List.snd_lt_of_mem_zipIdx hdeg, rfl⟩

end Cslib.BinaryField
