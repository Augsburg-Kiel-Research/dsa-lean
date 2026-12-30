/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPeaks
public import DSA.JoinSeparation

@[expose] public section

/-!
# Sharp lower order for pointwise boxing

At every fixed capacity b ≥ 2 the maximum excess D satisfies
K log₂(2K) ≤ 6 (48 b D)² for a sequence of arbitrarily large
unit instances. This uses the powers-of-four block subfamily.
The proof permits the same box to empty and reopen arbitrarily.
-/

namespace DSA.Join.Phases.Blocks
open Finset
open scoped Classical

variable {h b D : ℕ} {β : Type} {box : Job h → β}

theorem size_pow (h : ℕ) : size h = 2^(2*(h+1)) := by
  rw [pow_mul]
  rfl

theorem peak_large (h : ℕ) : h < (table h).peak := by
  apply lt_of_lt_of_le _ (peak_bounds h).1
  rw [size_pow,← pow_mul]
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))

theorem log_upper (h : ℕ) : (2*(table h).peak).log2 ≤ 6*(h+1) := by
  have hp := peak_large h
  have hk := (peak_bounds h).2
  have hh : h+1 ≤ 2^(h+1) := Nat.lt_two_pow_self.le
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega : 2*(table h).peak ≠ 0)).mpr
  calc
    _ ≤ 2*(2^(h+1)*size h^2) := Nat.mul_le_mul_left _
      (hk.trans (Nat.mul_le_mul_right _ hh))
    _ = 2^(1+(h+1)+2*(h+1)*2) := by rw [size_pow,pow_add,pow_add,pow_one,pow_mul 2 _ 2]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem excess (hb : 2 ≤ b) (hp : (table h).Packing box b D) :
    (h+1)*size h ≤ 48*b*D := by
  have hh := Nat.mul_le_mul_left 4 (Schedule.weight_bound hp hb)
  rw [weight] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0 < size h^2 from Nat.pow_pos (size_pos h))
  calc
    _ = (h+1)*size h^3 := by ring
    _ ≤ _ := hh
    _ = _ := by ring

theorem boxed (hb : 2 ≤ b) (hp : (table h).Packing box b D) :
    (table h).peak * (2*(table h).peak).log2 ≤ 6*(48*b*D)^2 := by
  calc
    _ ≤ (h+1)*size h^2 * (6*(h+1)) := Nat.mul_le_mul (peak_bounds h).2 (log_upper h)
    _ = 6*((h+1)*size h)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (excess hb hp) _)

/-- The unit instance, peak, and bound are simultaneous for all assignments
of requests to boxes. A box can have several connected components in time. -/
theorem pointwise_boxing (N : ℕ) (hb : 2 ≤ b) :
    let T := table N
    N < T.peak ∧ T.instanceOf.peak = (T.peak : ℚ) ∧ (∀ i, T.instanceOf.height i = 1) ∧
    ∀ {γ : Type} (f : Job N → γ) (D : ℕ), T.Packing f b D →
        T.peak * (2*T.peak).log2 ≤ 6*(48*b*D)^2 :=
  ⟨peak_large N,(table N).peak_eq,fun _ => rfl,fun _ _ hp => boxed hb hp⟩

end DSA.Join.Phases.Blocks
