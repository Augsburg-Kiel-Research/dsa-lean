/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
## Choosing the number of triples

The next admissible list length is obtained by rounding the exponent up
in base three. Each additional row is an isolated triple.
-/

namespace DSA.Hardness.Triples

theorem ternary_identity (ℓ : ℕ) : 2 * ((3^ℓ + 1) / 2) - 1 = 3^ℓ := by
  have odd : 3^ℓ % 2 = 1 := by
    induction ℓ with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  generalize 3^ℓ = t at odd ⊢
  omega

/-- Every smaller exponent gives too few rows for the unpadded list. -/
theorem padding_minimal {M j : ℕ} (hj : j < Nat.clog 3 (2*(21*M)-1)) :
    (3^j+1)/2 < 21*M := by
  have hu := Nat.pow_lt_of_lt_clog hj
  generalize 3^j = t at hu ⊢
  omega

/-- The selected exponent is positive, yields an admissible length, and
increases the number of triples by a factor of at most three. -/
theorem padding {M : ℕ} (h : 0 < M) :
    let ℓ := Nat.clog 3 (2*(21*M)-1)
    let m := (3^ℓ+1)/2
    1 ≤ ℓ ∧ 2*m-1 = 3^ℓ ∧ 21*M ≤ m ∧ m ≤ 63*M := by
  intro ℓ m
  have hp : 1 ≤ ℓ := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have hlo : 2*(21*M)-1 ≤ 3^ℓ := Nat.le_pow_clog (by decide : 1 < 3) _
  have prev := padding_minimal (M := M) (j := ℓ-1) (show ℓ-1 < ℓ by omega)
  have he : 3^ℓ = 3^(ℓ-1)*3 := by rw [← Nat.pow_succ, show (ℓ-1).succ = ℓ by omega]
  exact ⟨hp, ternary_identity ℓ, by omega, by omega⟩

end DSA.Hardness.Triples
