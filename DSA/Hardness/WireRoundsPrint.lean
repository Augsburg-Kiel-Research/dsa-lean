/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwo
public import DSA.Hardness.WireReduction
public import DSA.Hardness.TwoRounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

/-!
# Printing path instances without a spacing prefix

The second component of the query is the number of unpadded matching
rows. For either capacity the encoded path uses only the test calendar.
-/

namespace DSA.Hardness.Wire.Round
open Triples ClauseInput Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

def program14 (M : ℕ) (u : FormulaTable) : List Job :=
  make (84*Rounds.bits M+21) (21*M)
    (TwoCode.plan (Rounds.bits M) (21*M) (6*M) 3 (reports 0 u))

def program24 (M : ℕ) (u : FormulaTable) := sixTests M 0 (Rounds.bits M) u

theorem printed14 {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (hM : 0 < M) :
    Prints (job (TwoRounds.output F hM)) (program14 M u) :=
  TwoCode.emitted (Triples.values 0 F) (witnesses 0 F) (reports 0 u)
    (h.reports_eq 0) (by omega) (by decide : 3 ≤ 3)

theorem printed24 {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (hM : 0 < M) :
    Prints (job (Rounds.output F hM)) (program24 M u) :=
  sixTests_correct h 0 (Rounds.bits M) (by omega)

variable {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}

theorem poly_bits (hM : ComputableInPolyTime M e encUnary) :
    ComputableInPolyTime (fun z => Rounds.bits (M z)) e encUnary :=
  (unary_clog_const 2).comp (unary_mul' (const 21) hM)

theorem poly_program14 (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => program14 (M z) (u z)) e (encList encJob) := by
  have hm := unary_mul' (const 21) hM
  have hL := poly_bits hM
  have hf (g : ℕ) : ComputableInPolyTime (fun z : α × ℕ => reports 0 (u z.1) g z.2)
      (encProd e encUnary) Code.encPair :=
    poly_reports_of (const 0) (hu.comp (fst e encUnary)) (const g) (snd e encUnary)
  have hc := TwoCode.poly_plan (f := fun z => reports 0 (u z))
    hL hm (unary_mul' (const 6) hM) (const 3) hf
  exact poly_make (w := fun z => TwoCode.plan (Rounds.bits (M z)) (21*M z) (6*M z) 3
    (reports 0 (u z))) (unary_add' (unary_mul' (const 84) hL) (const 21)) hm hc

theorem poly_program24 (hM : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => program24 (M z) (u z)) e (encList encJob) :=
  poly_sixTests hM (const 0) (poly_bits hM) hu

def schedule (two : Bool) (φ : CNF ℕ) : List Job :=
  (if two then program14 else program24) (count φ) (sourceTable φ)

theorem poly_schedule (two : Bool) :
    ComputableInPolyTime (schedule two) encCNF (encList encJob) := by
  cases two
  · exact poly_program24 poly_count poly_sourceTable
  · exact poly_program14 poly_count poly_sourceTable

def reduce (two : Bool) (f : CNF ℕ → CNF ℕ) (C : ℕ) (φ : CNF ℕ) : Query :=
  (C * Nat.clog 2 (inputSize φ), 21*count (f φ), schedule two (f φ))

theorem poly_reduce (two : Bool) {f : CNF ℕ → CNF ℕ} (C : ℕ)
    (hf : ComputableInPolyTime f encCNF encCNF) :
    ComputableInPolyTime (reduce two f C) encCNF encQuery :=
  reduce_using hf (poly_accuracy C poly_inputSize) poly_count (unary_mul' (const 21) id')
    (poly_schedule two)

end DSA.Hardness.Wire.Round
