/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Transfer
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace DSA.Hardness

/-!
# Transferring a sublinear inner exponent

For each fixed positive C the parameter is d = C ⌈log₂ S⌉. We use
integer powers so that the estimate applies to a bit bound directly.
It holds for every sufficiently large S, without any monotonicity of g.
-/

/-- The integer formulation of g(d) = o(d) for a natural-valued g. -/
def SublinearExponent (g : ℕ → ℕ) : Prop :=
  ∀ a : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀, a * g d ≤ d

variable {g : ℕ → ℕ} {C : ℕ}

/-- After the parameter substitution, the outer exponent lies below
every positive power of S. The threshold may depend on the power. -/
theorem power_transfer (hg : SublinearExponent g) (hC : 0 < C) (r : ℕ) :
    ∃ S₀ : ℕ, ∀ S ≥ S₀, (2 ^ g (C * Nat.clog 2 S)) ^ r ≤ S := by
  obtain ⟨d₀, hg'⟩ := hg (C * (r+1))
  refine ⟨2 ^ d₀ + 1, fun S hS => ?_⟩
  have hp : 0 < 2 ^ d₀ := Nat.pow_pos (by decide)
  have hs : 2 ≤ S := by omega
  have hc : d₀ < Nat.clog 2 S := by
    by_contra! h
    have := (Nat.le_pow_clog (by decide : 1 < 2) S).trans
      (Nat.pow_le_pow_right (by decide) h)
    omega
  let d := C * Nat.clog 2 S
  have hd : d₀ ≤ d := hc.le.trans (Nat.le_mul_of_pos_left _ hC)
  have h := hg' d hd
  rw [Nat.mul_assoc] at h
  have he : (r+1) * g d ≤ Nat.clog 2 S := Nat.le_of_mul_le_mul_left h hC
  obtain ⟨_,eq,_,ub⟩ := exponent_bounds hs hC
  rw [eq] at ub
  change (2 ^ g d) ^ r ≤ S
  rw [← Nat.pow_mul, Nat.mul_comm (g d) r]
  by_cases hz : g d = 0
  · simp [hz]; omega
  · rw [Nat.succ_mul] at he
    have step : r * g d + 1 ≤ Nat.clog 2 S := by omega
    have small := (Nat.pow_le_pow_right (by decide : 0 < 2) step).trans_lt ub
    rw [Nat.pow_succ] at small
    omega

/-- Keeping the polynomial factor explicit, a doubly exponential bound
with sublinear inner exponent gives a square-root exponent in S.
The length of the reduction output must be bounded separately. -/
theorem square_root_time (hg : SublinearExponent g) (hC : 0 < C) :
    ∃ S₀ : ℕ, ∀ S ≥ S₀, ∀ N B a b c : ℕ, N ≤ (B+1)^a →
      b * (2 ^ (2 ^ g (C * Nat.clog 2 S)) * N^c) ≤
      b * (2 ^ Nat.sqrt S * (B+1)^(a*c)) := by
  obtain ⟨S₀, H⟩ := power_transfer hg hC 2
  refine ⟨S₀, fun S hS N B a b c hN => ?_⟩
  rw [Nat.pow_mul (B+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.le_sqrt'.mpr (H S hS)))
    (Nat.pow_le_pow_left hN c))

end DSA.Hardness
