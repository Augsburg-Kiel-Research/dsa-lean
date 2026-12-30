/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireParametric

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace Transfer

abbrev Budget := Parametric.Budget encQuery Prod.fst
abbrev Conclusions := Parametric.Conclusions encQuery Prod.fst

variable {D : Set Query → Prop} {C : ℕ} {r : CNF ℕ → Query}

theorem conclusions (hc : 0 < C) (hr : ComputableInPolyTime r encCNF encQuery)
    (denom : ∀ φ, (r φ).1 = C * Nat.clog 2 (inputSize φ))
    (ok : ∀ {A}, D A → ∀ φ, φ ∈ SAT ↔ r φ ∈ A) :
    Conclusions D C :=
  Parametric.conclusions (d := Prod.fst) hc hr denom ok

end Transfer
end DSA.Hardness.Wire
