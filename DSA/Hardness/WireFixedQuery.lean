/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFixedSchedule
public import DSA.Hardness.WireFixedQueryGap
public import DSA.Hardness.SourceSAT

@[expose] public section

/-!
# Single queries with exactly three or exactly six heights

Only the source gap determines the repetition counts and the integer
multipliers. The ratio denominator additionally uses the computed side
of the square and, for the six-height instance, the test length in bits.
-/

namespace DSA.Hardness.Wire.Fixed
open Triples ClauseInput ThreePadding Cslib.Logic.PL

def threeQuery (n C : ℕ) (φ : CNF ℕ) : Query :=
  (C*side (n*count φ), ThreePadding.peak (n*count φ), threeSchedule n φ)

def sixQuery (n C : ℕ) (φ : CNF ℕ) : Query :=
  let M := n*count φ
  (C*side M*bits M, sixPeak M, sixSchedule n φ)

noncomputable def threeCopies (b : ℚ) := repeats (adjusted b) incidence
noncomputable def sixCopies (b : ℚ) := sixRepeat (adjusted b) incidence

noncomputable def factorD (b : ℚ) (a : ℝ) :=
  ⌊a / fraction (adjusted b) 32 incidence⌋₊ + 1

noncomputable def threeFactor (b : ℚ) := factorD b (299*64)
noncomputable def sixFactor (b : ℚ) := factorD b (540*48)

theorem factorD_spec {b : ℚ} (hp : 0 < adjusted b) (a : ℝ) :
    0 < factorD b a ∧ a < factorD b a * fraction (adjusted b) 32 incidence := by
  refine ⟨Nat.succ_pos _, (div_lt_iff₀ (fraction_pos hp (by decide : 0 < 32) incidence)).mp ?_⟩
  rw [factorD,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem accuracy {n M : ℕ} (hm : 0 < n*M) (C : ℕ) :
    (C*side (n*M))^2 ≤ C^2*16*n*M := by
  have high := (row_bounds hm).2
  rw [rows_eq] at high
  rw [Nat.mul_pow, Nat.mul_assoc _ n M, Nat.mul_assoc (C^2) 16]
  exact Nat.mul_le_mul_left _ (by omega)

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem threeQuery_correct {A : Set Query}
    (sep : SeparatesOn (fun H => H = {5,6,32}) A) (φ : CNF ℕ) :
    let n := threeCopies b
    let C := threeFactor b
    let x := threeQuery n C (f φ)
    (φ.Satisfiable ↔ x ∈ A) ∧ x.1^2 ≤ C^2*16*n*count (f φ) := by
  intro n C x
  have hM := (count_bounds (f φ)).1
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have hn : 0 < n := repeats_pos hp incidence
  have pos := Nat.mul_pos hn hM
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  have hc := factorD_spec hp (299*64)
  have ok := threeTest hM (occurrence (f φ)) hp v.2.2.2.1 v.2.2.2.2 hc.1 hc.2 sep
    (repeatedSource_represents (repeats (adjusted b) incidence) (f φ))
  refine ⟨?_,accuracy pos C⟩
  dsimp only [x,threeQuery,n,C,threeCopies,threeFactor,threeSchedule]
  exact ok

theorem sixQuery_correct {A : Set Query}
    (sep : SeparatesOn (fun H => H = {5,6,7,12,24,48}) A) (φ : CNF ℕ) :
    let n := sixCopies b
    let C := sixFactor b
    let x := sixQuery n C (f φ)
    (φ.Satisfiable ↔ x ∈ A) ∧ x.1^2 ≤ C^2*16*n*count (f φ)*(bits (n*count (f φ)))^2 := by
  intro n C x
  have hM := (count_bounds (f φ)).1
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have hn : 0 < n := sixRepeat_pos (adjusted b) incidence
  have pos := Nat.mul_pos hn hM
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  have hc := factorD_spec hp (540*48)
  have ok := sixTest hM (occurrence (f φ)) hp v.2.2.2.1 v.2.2.2.2 hc.1 hc.2 sep
    (repeatedSource_represents (sixRepeat (adjusted b) incidence) (f φ))
  constructor
  · dsimp only [x,sixQuery,n,C,sixCopies,sixFactor,sixSchedule]
    exact ok
  change (C*side (n*count (f φ))*bits (n*count (f φ)))^2 ≤ _
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (accuracy pos C)

end DSA.Hardness.Wire.Fixed
