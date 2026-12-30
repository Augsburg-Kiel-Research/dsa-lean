/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridQueryGap

@[expose] public section

/-!
# Single accuracy queries for both logarithmic grids

The two constructions use one repetition factor and one accuracy
multiplier. Their peaks, palettes, and relative forbidden intervals
are specified on the actual lists before the decision test.
-/

namespace DSA.Hardness.Wire.GridProgram
open Triples GridPadding ClauseInput Cslib.Logic.PL

def smallQuery (n C : ℕ) (φ : CNF ℕ) : Query :=
  let K := smallPeak (n*count φ)
  (C*Nat.clog 2 K,K,smallSchedule n φ)

def largeQuery (n C : ℕ) (φ : CNF ℕ) : Query :=
  let K := largePeak (n*count φ)
  (C*Nat.clog 2 K,K,largeSchedule n φ)

noncomputable def copies (b : ℚ) := repeats (adjusted b) incidence
noncomputable def smallGain (b : ℚ) := fraction (adjusted b) 126 incidence / 10752
noncomputable def largeGain (b : ℚ) := fraction (adjusted b) 126 incidence / 73920
noncomputable def factorD (b : ℚ) := ⌊1 / largeGain b⌋₊ + 2

theorem copies_pos (b : ℚ) : 0 < copies b := repeats_pos (adjusted b) incidence

theorem factorD_spec {b : ℚ} (hp : 0 < adjusted b) :
    1 < factorD b ∧ 1 < factorD b*smallGain b ∧ 1 < factorD b*largeGain b := by
  have pos := fraction_pos hp (by decide : 0 < 126) incidence
  have hg : 0 < largeGain b := by unfold largeGain; positivity
  have cmp : largeGain b ≤ smallGain b := by
    unfold largeGain smallGain
    exact div_le_div_of_nonneg_left pos.le (by norm_num) (by norm_num)
  have bound : 1 < factorD b * largeGain b := by
    apply (div_lt_iff₀ hg).mp
    rw [factorD,Nat.cast_add,Nat.cast_ofNat]
    exact (Nat.lt_floor_add_one _).trans (by linarith)
  exact ⟨by unfold factorD; omega,
    bound.trans_le (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg _)),bound⟩

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem small_print (φ : CNF ℕ) :
    let M := copies b*count (f φ)
    PrintedGap (smallSchedule (copies b) (f φ)) (smallSet (side M)) (smallPeak M)
      (smallGain b) φ.Satisfiable := by
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  exact small_formula (count_bounds (f φ)).1 (occurrence (f φ)) hp v.2.2.2.1 v.2.2.2.2
    (repeatedSource_represents (copies b) (f φ))

theorem large_print (φ : CNF ℕ) :
    let M := copies b*count (f φ)
    PrintedGap (largeSchedule (copies b) (f φ)) (largeSet (side M) (bits M)) (largePeak M)
      (largeGain b) φ.Satisfiable := by
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  exact large_formula (count_bounds (f φ)).1 (occurrence (f φ)) hp v.2.2.2.1 v.2.2.2.2
    (repeatedSource_represents (copies b) (f φ))

theorem smallQuery_correct {A : Set Query} (sep : SeparatesOn smallPalette A) (φ : CNF ℕ) :
    let n := copies b
    let x := smallQuery n (factorD b) (f φ)
    (φ.Satisfiable ↔ x ∈ A) ∧ x.2.1 ≤ 42336*n*count (f φ) := by
  intro n x
  have pos : 0 < n*count (f φ) := Nat.mul_pos (copies_pos b) (count_bounds _).1
  have hc := factorD_spec (ClauseInput.positive (Rat.cast_pos.mpr h.positive))
  have pal := small_palette ((ClauseInput.source (f φ)).replicate n) pos
  refine ⟨(small_print h φ).separates pal hc.1 hc.2.1 sep,?_⟩
  exact (small_peak_bounds pos).2.trans_eq (Nat.mul_assoc _ n _).symm

theorem largeQuery_correct {A : Set Query} (sep : SeparatesOn largePalette A) (φ : CNF ℕ) :
    let n := copies b
    let x := largeQuery n (factorD b) (f φ)
    (φ.Satisfiable ↔ x ∈ A) ∧ x.2.1 ≤ 423360*n*count (f φ)*bits (n*count (f φ)) := by
  intro n x
  have pos : 0 < n*count (f φ) := Nat.mul_pos (copies_pos b) (count_bounds _).1
  have hc := factorD_spec (ClauseInput.positive (Rat.cast_pos.mpr h.positive))
  have pal := large_palette ((ClauseInput.source (f φ)).replicate n) pos
  refine ⟨(large_print h φ).separates pal hc.1 hc.2.2 sep,?_⟩
  exact (large_peak_bounds pos).2.trans_eq (by rw [← Nat.mul_assoc 423360])

end DSA.Hardness.Wire.GridProgram
