/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridSource
public import DSA.Hardness.WireTransfer
public import DSA.Hardness.WireGridQueryTime

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram
open GridPadding

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem small_conclusions :
    ∃ C, Transfer.Conclusions (SeparatesOn smallPalette) C := by
  let n := copies b
  let a := degree n L p
  have pos : 0 < smallGain b := (small_print h []).positive
  obtain ⟨C,hC,hg⟩ := gain a pos
  have cp := Nat.zero_lt_of_lt hC
  refine ⟨C,Transfer.conclusions cp
    (reduce_using h.time (poly_accuracy C poly_inputSize) (poly_repeatedCount n)
      poly_smallPeak (poly_smallSchedule n)) (fun _ => rfl) ?_⟩
  intro A sep φ
  have hm := Nat.mul_pos (copies_pos b) (count_bounds (f φ)).1
  have hh := small_palette ((ClauseInput.source (f φ)).replicate n) hm
  have gap := small_print h φ
  have hs : 2 ≤ inputSize φ := le_max_left _ _
  have bound := (power_bound h (copies_pos b) φ).1
  exact gap.separates_at hh (exponent_bounds hs cp).1
    (DSA.Hardness.separation hs gap.low bound hC hg).2 sep

theorem large_conclusions :
    ∃ C, Transfer.Conclusions (SeparatesOn largePalette) C := by
  let n := copies b
  let a := degree n L p
  have pos : 0 < largeGain b := (large_print h []).positive
  obtain ⟨C,hC,hg⟩ := gain a pos
  have cp := Nat.zero_lt_of_lt hC
  refine ⟨C,Transfer.conclusions cp
    (reduce_using h.time (poly_accuracy C poly_inputSize) (poly_repeatedCount n)
      poly_largePeak (poly_largeSchedule n)) (fun _ => rfl) ?_⟩
  intro A sep φ
  have hm := Nat.mul_pos (copies_pos b) (count_bounds (f φ)).1
  have hh := large_palette ((ClauseInput.source (f φ)).replicate n) hm
  have gap := large_print h φ
  have hs : 2 ≤ inputSize φ := le_max_left _ _
  have bound := (power_bound h (copies_pos b) φ).2
  exact gap.separates_at hh (exponent_bounds hs cp).1
    (DSA.Hardness.separation hs gap.low bound hC hg).2 sep

end GridProgram
end DSA.Hardness.Wire
