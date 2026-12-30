/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTransfer

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace Transfer

/-- The same call and the same accuracy work in the deterministic
and bounded-error models. -/
def Call (D : Set Query → Prop) (C : ℕ) :=
  0 < C ∧ ∃ r : CNF ℕ → Query, ComputableInPolyTime r encCNF encQuery ∧
    (∀ φ, (r φ).1 = C * Nat.clog 2 (inputSize φ)) ∧
    ∀ {A}, D A → ∀ φ, φ ∈ SAT ↔ r φ ∈ A

theorem Call.deterministic {D : Set Query → Prop} {C : ℕ} (h : Call D C) :
    Conclusions D C := by
  obtain ⟨hc,r,hr,denom,ok⟩ := h
  exact conclusions hc hr denom ok

end Transfer
end DSA.Hardness.Wire
