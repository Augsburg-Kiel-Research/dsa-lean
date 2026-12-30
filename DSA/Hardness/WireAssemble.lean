/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireParameters
public import DSA.Hardness.ReportTime
public import DSA.Hardness.FrontTime

@[expose] public section

namespace DSA.Hardness.Wire
open Triples Triples.Basic Tests

/-- The order on the tests depends only on the flattened formula. -/
def events (M : ℕ) (t : FormulaTable) :=
  Code.plan (bits M) (rows M) (6*M+extra M) (210*bits M) (reports (extra M) t)

def steps (M : ℕ) := 56*bits M+12

def assemble (M : ℕ) (t : FormulaTable) : List Job :=
  join (endSlot M) (duration (steps M) (events M t))
    (front (roots M) (depth M-start M) (unitHeight M))
    (make (steps M) (rows M) (events M t))

variable {M V : ℕ} {F : Formula M V} {t : FormulaTable}

theorem events_faithful (h : Represents t F) (hM : 0 < M) :
    Faithful ((scale hM).tests (Triples.values (extra M) F) (witnesses (extra M) F))
      (events M t) :=
  Code.faithful _ _ _ (h.reports_eq (extra M)) (scale hM).rows_pos (scale hM).large

theorem assemble_correct (h : Represents t F) (hM : 0 < M) :
    Prints (job (output F hM)) (assemble M t) := by
  let C := (scale hM).tests (Triples.values (extra M) F) (witnesses (extra M) F)
  have f : Faithful C (events M t) := events_faithful h hM
  have n : steps M = C.last+1 := by
    unfold steps C Prefix.Scale.tests
    rw [compile_last]
    unfold rows
    rw [length_program]
    omega
  have init : Prints (item (scale hM).front.P)
      (front (roots M) (depth M-start M) (unitHeight M)) :=
    front_spec _ _ (Nat.mul_pos (by decide : 0 < 120) (scale hM).pos)
  rw [assemble,n,endSlot_eq hM,f.duration (scale hM).rows_pos]
  exact prints_join init f.make

end DSA.Hardness.Wire
