/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridFront
public import DSA.Hardness.ArityTimeTables
public import DSA.Hardness.ReportTime
public import DSA.Hardness.WireTwoTime
public import DSA.Hardness.WirePlanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Printing both logarithmic grid schedules from a formula

The smaller grid uses the two-height test calendar and multiplies each
request height by six. The larger one uses ordinary tests at a unit
determined by the padded bit length. In either case the grid follows
the actual test duration, including the final checkpoint.
-/

namespace DSA.Hardness.Wire
open Triples Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

namespace GridProgram
open GridPadding (side rows bits extra scale)

def sixfold (j : Job) : Job := (j.1,j.2.1,6*j.2.2)

def shortTests (M : ℕ) (u : FormulaTable) : List Job :=
  (make (84*bits M+21) (rows M)
    (TwoCode.plan (bits M) (rows M) (6*M+extra M) 3 (reports (extra M) u))).map sixfold

def longTests (M : ℕ) (u : FormulaTable) : List Job :=
  make (56*bits M+12) (rows M)
    (Code.plan (bits M) (rows M) (6*M+extra M) (210*bits M) (reports (extra M) u))

def small (M : ℕ) (s : FormulaTable) : List Job :=
  Array.smallGrid M (84*bits M*rows M+24) (shortTests M s)

def large (M : ℕ) (s : FormulaTable) : List Job :=
  Array.largeGrid M (56*bits M*rows M+15) (longTests M s)

theorem small_correct {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (hM : 0 < M) :
    Prints (job (GridPadding.smallOutput F hM)) (small M u) := by
  let s := scale hM
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  have printed : Prints (job (s.smallTests v W)) (shortTests M u) :=
    (TwoCode.emitted (L := bits M) v W (reports (extra M) u) (h.reports_eq (extra M))
      s.rows_pos (by decide : 3 ≤ 3)).map sixfold
  have time : (s.smallTests v W).T = 84*bits M*rows M+24 :=
    Nat.succ.inj (GridFour.slots v W (bits M) s.rows_pos)
  have result := Array.smallGrid_ok F hM printed
  rw [time] at result
  exact result

theorem large_correct {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (hM : 0 < M) :
    Prints (job (GridPadding.largeOutput F hM)) (large M u) := by
  let s := scale hM
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  have printed : Prints (job (s.largeTests v W)) (longTests M u) :=
    Code.emitted v W (reports (extra M) u) (h.reports_eq (extra M)) s.rows_pos s.unit_ge
  have time : (s.largeTests v W).T = 56*bits M*rows M+15 :=
    Nat.succ.inj (Tests.program_slots v W (bits M) _ s.rows_pos s.unit_ge)
  have result := Array.largeGrid_ok F hM printed
  rw [time] at result
  exact result

variable {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}

private theorem poly_reports_at (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) (g : ℕ) :
    ComputableInPolyTime (fun z : α × ℕ => reports (extra (M z.1)) (u z.1) g z.2)
      (encProd e encUnary) Code.encPair :=
  poly_reports_of ((GridPadding.poly_extra.comp hM).comp (fst e encUnary))
    (hu.comp (fst e encUnary)) (const g) (snd e encUnary)

private theorem poly_sixfold : ComputableInPolyTime sixfold encJob encJob := by
  have rest := snd encUnary (encProd encUnary encUnary)
  exact (fst _ _).prod (rest.fst'.prod (unary_mul' (const 6) rest.snd'))

theorem poly_shortTests (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => shortTests (M z) (u z)) e (encList encJob) := by
  have hL := GridPadding.poly_bits.comp hM
  have hm := GridPadding.poly_rows.comp hM
  have hq := unary_add' (unary_mul' (const 6) hM) (GridPadding.poly_extra.comp hM)
  have hc := TwoCode.poly_plan (f := fun z => reports (extra (M z)) (u z))
    hL hm hq (const 3) (poly_reports_at hM hu)
  have print := poly_make (w := fun z => TwoCode.plan (bits (M z)) (rows (M z))
    (6*M z+extra (M z)) 3 (reports (extra (M z)) (u z)))
    (unary_add' (unary_mul' (const 84) hL) (const 21)) hm hc
  exact mapWithInput print (poly_sixfold.comp (snd e encJob))

theorem poly_longTests (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => longTests (M z) (u z)) e (encList encJob) := by
  have hL := GridPadding.poly_bits.comp hM
  have hm := GridPadding.poly_rows.comp hM
  have hq := unary_add' (unary_mul' (const 6) hM) (GridPadding.poly_extra.comp hM)
  have hc := Code.poly_plan (f := fun z => reports (extra (M z)) (u z))
    hL hm hq (unary_mul' (const 210) hL) (poly_reports_at hM hu)
  exact poly_make (w := fun z => Code.plan (bits (M z)) (rows (M z))
    (6*M z+extra (M z)) (210*bits (M z)) (reports (extra (M z)) (u z)))
    (unary_add' (unary_mul' (const 56) hL) (const 12)) hm hc

theorem poly_small (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => small (M z) (u z)) e (encList encJob) := by
  have hL := GridPadding.poly_bits.comp hM
  have hm := GridPadding.poly_rows.comp hM
  have time := unary_add' (unary_mul' (unary_mul' (const 84) hL) hm) (const 24)
  exact Array.poly_smallGrid hM time (poly_shortTests hM hu)

theorem poly_large (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => large (M z) (u z)) e (encList encJob) := by
  have hL := GridPadding.poly_bits.comp hM
  have hm := GridPadding.poly_rows.comp hM
  have time := unary_add' (unary_mul' (unary_mul' (const 56) hL) hm) (const 15)
  exact Array.poly_largeGrid hM time (poly_longTests hM hu)

end GridProgram

def smallSchedule (n : ℕ) (φ : CNF ℕ) : List Job :=
  GridProgram.small (n*ClauseInput.count φ) (repeatedSource n φ)

def largeSchedule (n : ℕ) (φ : CNF ℕ) : List Job :=
  GridProgram.large (n*ClauseInput.count φ) (repeatedSource n φ)

theorem smallSchedule_correct (n : ℕ) (φ : CNF ℕ) (hn : 0 < n) :
    Prints (job (GridPadding.smallOutput ((ClauseInput.source φ).replicate n)
      (Nat.mul_pos hn (ClauseInput.count_bounds φ).1))) (smallSchedule n φ) :=
  GridProgram.small_correct (repeatedSource_represents n φ)
    (Nat.mul_pos hn (ClauseInput.count_bounds φ).1)

theorem largeSchedule_correct (n : ℕ) (φ : CNF ℕ) (hn : 0 < n) :
    Prints (job (GridPadding.largeOutput ((ClauseInput.source φ).replicate n)
      (Nat.mul_pos hn (ClauseInput.count_bounds φ).1))) (largeSchedule n φ) :=
  GridProgram.large_correct (repeatedSource_represents n φ)
    (Nat.mul_pos hn (ClauseInput.count_bounds φ).1)

theorem poly_smallSchedule (n : ℕ) :
    ComputableInPolyTime (smallSchedule n) encCNF (encList encJob) :=
  GridProgram.poly_small (poly_repeatedCount n) (poly_repeatedSource n)

theorem poly_largeSchedule (n : ℕ) :
    ComputableInPolyTime (largeSchedule n) encCNF (encList encJob) :=
  GridProgram.poly_large (poly_repeatedCount n) (poly_repeatedSource n)

end DSA.Hardness.Wire
