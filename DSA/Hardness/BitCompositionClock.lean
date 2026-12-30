/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitCompositionPoly
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Comparing natural and real time budgets
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM

theorem rounded_clock {α : Type} {t : α → ℕ} {c : ℕ} {T : α → ℝ}
    (ht : ∀ a, (t a : ℝ) ≤ c * T a + c) :
    PolyBounded (fun a => ⌈T a⌉₊) t := by
  refine PolyBounded.of_forall_le c 1 fun a => ?_
  rw [pow_one,mul_add,mul_one]
  have h : (t a : ℝ) ≤ c * (⌈T a⌉₊ : ℝ) + c := (ht a).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)) le_rfl)
  exact_mod_cast h

theorem integer_clock (C d k n : ℕ) :
    (2 : ℝ) ^ (C * (Nat.log 2 n + 1 : ℝ) ^ (k : ℝ)) * (n + 1 : ℝ)^d =
      ((2^(C*(Nat.log 2 n + 1)^k) * (n+1)^d : ℕ) : ℝ) := by
  have E : (C : ℝ) * (Nat.log 2 n + 1 : ℝ) ^ (k : ℝ) =
      ((C * (Nat.log 2 n + 1)^k : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  rw [E, Real.rpow_natCast]
  push_cast
  rfl

theorem unit_clock (k n : ℕ) :
    (2 : ℝ) ^ ((1 : ℕ) * (Nat.log 2 n + 1 : ℝ) ^ (k : ℝ)) * (n + 1 : ℝ)^0 =
      ((2^((Nat.log 2 n + 1)^k) : ℕ) : ℝ) := by
  rw [integer_clock]
  simp

theorem clock_bound (C d k n : ℕ) :
    (2 : ℝ) ^ (C * (Nat.log 2 n + 1 : ℝ) ^ (k : ℝ)) * (n + 1 : ℝ)^d ≤
      ((2^(C+d) : ℕ) : ℝ) * ((2^((Nat.log 2 n+1)^(C+d+(k+1))) : ℕ) : ℝ)
        + ((2^(C+d) : ℕ) : ℝ) := by
  rw [integer_clock]
  refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact_mod_cast absorb C d k n

end DSA.Hardness.Bit
