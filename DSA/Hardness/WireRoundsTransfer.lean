/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireRounds
public import DSA.Hardness.WireTransfer

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace Round

theorem conclusions (two : Bool) {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) :
    Transfer.Conclusions (Separates two) (multiplier L p b) :=
  Transfer.conclusions (D := Separates two) (Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1)
    (poly_reduce two (multiplier L p b) h.time) (fun _ => rfl) (fun sep φ => (reduction two h sep φ).2.1)

end Round
end DSA.Hardness.Wire
