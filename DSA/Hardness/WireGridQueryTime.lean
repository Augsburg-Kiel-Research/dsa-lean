/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridQuery
public import DSA.Hardness.WireSource

@[expose] public section

/-!
# Bit complexity for logarithmic grid queries

Both constructions compute all jobs and both integers in polynomial
time. The textual input and the query use binary integer encodings.
-/

namespace DSA.Hardness.Wire.GridProgram
open Triples GridPadding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

theorem poly_smallQuery (n C : ℕ) :
    ComputableInPolyTime (smallQuery n C) encCNF encQuery := by
  have hk := poly_smallPeak.comp (poly_repeatedCount n)
  exact poly_combine (unary_mul' (const C) ((unary_clog_const 2).comp hk)) hk
    (poly_smallSchedule n)

theorem poly_largeQuery (n C : ℕ) :
    ComputableInPolyTime (largeQuery n C) encCNF encQuery := by
  have hk := poly_largePeak.comp (poly_repeatedCount n)
  exact poly_combine (unary_mul' (const C) ((unary_clog_const 2).comp hk)) hk
    (poly_largeSchedule n)

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : ClauseInput.GapMap f L p b)
include h

theorem poly_small_input :
    ComputableInPolyTime (fun φ => smallSchedule (copies b) (f φ)) encCNF
      (encList encBinaryJob) :=
  poly_binary_jobs ((poly_smallSchedule _).comp h.time)

theorem poly_large_input :
    ComputableInPolyTime (fun φ => largeSchedule (copies b) (f φ)) encCNF
      (encList encBinaryJob) :=
  poly_binary_jobs ((poly_largeSchedule _).comp h.time)

end DSA.Hardness.Wire.GridProgram
