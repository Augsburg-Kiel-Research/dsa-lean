/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFixedQuery
public import DSA.Hardness.WireSource

@[expose] public section

namespace DSA.Hardness.Wire.Fixed
open Triples ThreePadding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

private theorem poly_of {m : CNF ℕ → ℕ} {d k : ℕ → ℕ} {l : CNF ℕ → List Job}
    (hm : ComputableInPolyTime m encCNF encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hl : ComputableInPolyTime l encCNF (encList encJob)) :
    ComputableInPolyTime (fun φ => (d (m φ),k (m φ),l φ)) encCNF encQuery :=
  poly_combine (hd.comp hm) (hk.comp hm) hl

theorem poly_threeQuery (n C : ℕ) :
    ComputableInPolyTime (threeQuery n C) encCNF encQuery :=
  poly_of (poly_repeatedCount n) (unary_mul' (const C) poly_side)
    ThreePadding.poly_peak (poly_threeSchedule n)

theorem poly_sixQuery (n C : ℕ) :
    ComputableInPolyTime (sixQuery n C) encCNF encQuery :=
  poly_of (poly_repeatedCount n) (unary_mul' (unary_mul' (const C) poly_side) ThreePadding.poly_bits)
    poly_sixPeak (poly_sixSchedule n)

end DSA.Hardness.Wire.Fixed
