/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFillTransfer
public import DSA.Hardness.WireTransfer

@[expose] public section

/-!
# Native time exclusions with constant load

The extra jobs are created before the call. The accuracy denominator
is still computed from the original formula, and one comparison gives
the decision after the call.
-/

namespace DSA.Hardness.Wire.Fill
open Triples ClauseInput Cslib.Logic.PL

abbrev Budget := Transfer.Budget Separates
abbrev Conclusions := Transfer.Conclusions Separates

theorem conclusions {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b) :
    Conclusions (multiplier L p b) :=
  Transfer.conclusions (D := Separates) (Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1)
    (poly_reduce (multiplier L p b) h.time) (fun _ => rfl) (fun sep φ => (reduction h sep φ).2.1)

end DSA.Hardness.Wire.Fill
