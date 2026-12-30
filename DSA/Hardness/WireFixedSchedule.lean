/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwo
public import DSA.Hardness.FixedTimeArrayProgram
public import DSA.Hardness.FixedTimeParameters
public import DSA.Hardness.ArityTimeTables
public import DSA.Hardness.ThreeOutput

@[expose] public section

/-!
# Printing the complete three-height and six-height schedules

Both arrays are driven by the same repeated table and padded dimensions.
The calendar determines the start of the column departures.
-/

namespace DSA.Hardness.Wire
open Triples Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

namespace Fixed
open ThreePadding

def three (M : ℕ) (u : FormulaTable) : List Job :=
  Array.three (side M) (84*bits M*rows M+24) (threeTests M (extra M) (bits M) u)

def six (M : ℕ) (u : FormulaTable) : List Job :=
  Array.six (side M) (56*bits M*rows M+15) (sixTests M (extra M) (bits M) u)

theorem three_correct {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (hM : 0 < M) :
    Prints (job (output F hM)) (three M u) := by
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  have time : (Three.tests v W (bits M) (rows_pos hM)).tape.T = 84*bits M*rows M+24 :=
    Nat.succ.inj (Two.program_slots v W (bits M) 5 (rows_pos hM) (by decide))
  have result := Array.three_ok (side_pos hM)
    (threeTests_correct h (extra M) (bits M) (rows_pos hM))
  rw [time] at result
  exact result

theorem six_correct {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (hM : 0 < M) :
    Prints (job (sixOutput F hM)) (six M u) := by
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  have time : (Grid.sixTests v W (bits M) (rows_pos hM)).tape.T = 56*bits M*rows M+15 :=
    Nat.succ.inj (Tests.program_slots v W (bits M) 6 (rows_pos hM) (by decide))
  have result := Array.six_ok (six_side_pos hM)
    (sixTests_correct h (extra M) (bits M) (rows_pos hM))
  rw [time] at result
  exact result

variable {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}

theorem poly_three (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => three (M z) (u z)) e (encList encJob) := by
  have hL := poly_bits.comp hM
  have hT := unary_add' (unary_mul' (unary_mul' (const 84) hL) (poly_rows.comp hM)) (const 24)
  exact Array.poly_three (poly_side.comp hM) hT (poly_threeTests hM (poly_extra.comp hM) hL hu)

theorem poly_six (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => six (M z) (u z)) e (encList encJob) := by
  have hL := poly_bits.comp hM
  have hT := unary_add' (unary_mul' (unary_mul' (const 56) hL) (poly_rows.comp hM)) (const 15)
  exact Array.poly_six (poly_side.comp hM) hT (poly_sixTests hM (poly_extra.comp hM) hL hu)

end Fixed

def threeSchedule (n : ℕ) (φ : CNF ℕ) : List Job :=
  Fixed.three (n*ClauseInput.count φ) (repeatedSource n φ)

def sixSchedule (n : ℕ) (φ : CNF ℕ) : List Job :=
  Fixed.six (n*ClauseInput.count φ) (repeatedSource n φ)

theorem threeSchedule_correct (n : ℕ) (φ : CNF ℕ) (hn : 0 < n) :
    Prints (job (ThreePadding.output ((ClauseInput.source φ).replicate n)
      (Nat.mul_pos hn (ClauseInput.count_bounds φ).1))) (threeSchedule n φ) :=
  Fixed.three_correct (repeatedSource_represents n φ) (Nat.mul_pos hn (ClauseInput.count_bounds φ).1)

theorem sixSchedule_correct (n : ℕ) (φ : CNF ℕ) (hn : 0 < n) :
    Prints (job (ThreePadding.sixOutput ((ClauseInput.source φ).replicate n)
      (Nat.mul_pos hn (ClauseInput.count_bounds φ).1))) (sixSchedule n φ) :=
  Fixed.six_correct (repeatedSource_represents n φ) (Nat.mul_pos hn (ClauseInput.count_bounds φ).1)

theorem poly_threeSchedule (n : ℕ) :
    ComputableInPolyTime (threeSchedule n) encCNF (encList encJob) :=
  Fixed.poly_three (poly_repeatedCount n) (poly_repeatedSource n)

theorem poly_sixSchedule (n : ℕ) :
    ComputableInPolyTime (sixSchedule n) encCNF (encList encJob) :=
  Fixed.poly_six (poly_repeatedCount n) (poly_repeatedSource n)

end DSA.Hardness.Wire
