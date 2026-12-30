/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireSource
public import DSA.Hardness.GridScalePadding

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram
open GridPadding

/-- A common power bound for the two choices of scale. -/
def degree (n L p : ℕ) :=
  let e := Nat.clog 2 n + (Nat.clog 2 ((L+1)*incidence) + 2*p)
  26 + e + e

theorem grid_bounds {S M e : ℕ} (hS : 2 ≤ S) (hm : 0 < M) (he : M ≤ S^e) :
    smallPeak M ≤ S^(26+e+e) ∧ largePeak M ≤ S^(26+e+e) := by
  have large : 423360*126 ≤ S^26 :=
    le_trans (by decide : 423360*126 ≤ 2^26) (Nat.pow_le_pow_left hS _)
  have hc : bits M ≤ 126*M :=
    le_trans (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) (row_bounds hm).2
  rw [pow_add,pow_add]
  have high := Nat.mul_le_mul (Nat.mul_le_mul large he) he
  refine ⟨(small_peak_bounds hm).2.trans (le_trans ?_ high),
    (large_peak_bounds hm).2.trans (le_trans ?_ high)⟩
  · have := Nat.le_mul_of_pos_right (423360*126*M) hm
    omega
  · exact (Nat.mul_le_mul_left _ hc).trans_eq (by ring)

theorem power_bound {f : CNF ℕ → CNF ℕ} {L p n : ℕ} {b : ℚ}
    (h : GapMap f L p b) (hn : 0 < n) (φ : CNF ℕ) :
    let M := n*count (f φ)
    smallPeak M ≤ inputSize φ ^ degree n L p ∧ largePeak M ≤ inputSize φ ^ degree n L p := by
  have two : 2 ≤ inputSize φ := le_max_left _ _
  have bound : (f φ).length ≤ L*(inputSize φ+1)^p :=
    (h.size φ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (le_max_right _ _) _) _))
  apply grid_bounds two (Nat.mul_pos hn (count_bounds _).1)
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_left two _)) (polynomial_count two bound)

/-- There is no need to evaluate the gain on the input. This
multiplier is fixed once the family is chosen. -/
theorem gain {γ : ℝ} (a : ℕ) (hγ : 0 < γ) :
    ∃ C : ℕ, a < C ∧ (a : ℝ) < C*γ := by
  obtain ⟨c,hc⟩ := exists_nat_gt ((a : ℝ)/γ)
  refine ⟨a + c + 1,by omega,?_⟩
  apply (div_lt_iff₀ hγ).mp
  exact hc.trans_le (Nat.cast_le.mpr (by omega))

end GridProgram
end DSA.Hardness.Wire
