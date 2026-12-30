/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFacts
public import DSA.Hardness.RoundsGap
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A common choice of the accuracy denominator

The DSA multiplier also suffices for both path problems. The number of
bits needed to index the unpadded rows is at most the logarithm of the
peak used in the padded DSA reduction.
-/

namespace DSA.Hardness.Wire.Round
open Triples ClauseInput Cslib.Logic.PL

def factor (two : Bool) : ℝ := if two then 442 else 250

theorem factor_bounds (two : Bool) : 0 < factor two ∧ factor two ≤ 15120 := by
  cases two <;> norm_num [factor]

private theorem compare (two : Bool) {β : ℝ} (hβ : 0 < β) :
    coefficient β ≤ fraction (adjusted β) 21 incidence / factor two := by
  have pos := ClauseInput.positive hβ
  have bound : fraction (adjusted β) 63 incidence ≤ fraction (adjusted β) 21 incidence := by
    unfold fraction
    apply div_le_div_of_nonneg_left pos.le
    · positivity
    · exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact (div_le_div_of_nonneg_right bound (by norm_num : (0 : ℝ) ≤ 15120)).trans
    (div_le_div_of_nonneg_left (fraction_pos pos (by decide : 0 < 21) incidence).le
      (factor_bounds two).1 (factor_bounds two).2)

private theorem compare_size (φ : CNF ℕ) :
    21*count φ ≤ ClauseInput.peak φ ∧ (Rounds.bits (count φ) : ℝ) ≤
      Real.log (ClauseInput.peak φ) / Real.log 2 := by
  have p := Basic.scale (count_bounds φ).1
  obtain ⟨hl,_,low,_,hi⟩ := peak_bounds p.size p.bits p.peak
  have le := (Basic.row_bounds (count_bounds φ).1).1
  exact ⟨le.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hl)).trans low),
    (Nat.cast_le.mpr (Nat.clog_mono_right 2 le)).trans hi⟩

theorem margin (two : Bool) {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) (φ : CNF ℕ) :
    let C := multiplier L p b
    let d := C*Nat.clog 2 (inputSize φ)
    let M := count (f φ)
    0 < d ∧ 21*M ≤ 2^d ∧ inputSize φ ≤ 2^(d/C) ∧ 2^(d/C) < 2*inputSize φ ∧
    1/(d : ℝ) < fraction (adjusted b) 21 incidence / (factor two * Rounds.bits M) := by
  intro C d M
  have hβ : 0 < (b : ℝ) := Rat.cast_pos.mpr h.positive
  obtain ⟨bound,_,lo,hi,call⟩ := h.call φ
  obtain ⟨small,bits⟩ := compare_size (f φ)
  refine ⟨call.positive,small.trans call.peak_bound,lo,hi,?_⟩
  obtain ⟨hc,large⟩ := multiplier_spec L p h.positive
  rw [min_eq_left (show (b : ℝ) ≤ 1/2 by simpa using (Rat.cast_le (K := ℝ)).mpr h.half)] at large
  have strict := (DSA.Hardness.separation (show 2 ≤ inputSize φ from le_max_left _ _)
    (peak_low (f φ)) bound.2 hc large).2
  have hl : (0 : ℝ) < Rounds.bits M :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (Rounds.bits_lower (count_bounds (f φ)).1))
  rw [div_mul_eq_div_div]
  exact strict.trans_le ((div_le_div_of_nonneg_left (coefficient_pos hβ).le hl bits).trans
    (div_le_div_of_nonneg_right (compare two hβ) hl.le))

end DSA.Hardness.Wire.Round
