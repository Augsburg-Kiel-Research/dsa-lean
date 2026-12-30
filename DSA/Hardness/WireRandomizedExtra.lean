/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAdviceShape
public import DSA.Hardness.WireRoundDecision
public import DSA.Hardness.WireGridRoot
public import DSA.Hardness.RandomizedTransfer

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


theorem Transfer.Call.randomized {D : Set Query → Prop} {C : ℕ} (h : Transfer.Call D C) :
    DSA.Hardness.Randomized.Conclusions encQuery Prod.fst D C := by
  obtain ⟨hc,r,hr,denom,ok⟩ := h
  exact DSA.Hardness.Randomized.conclusions hc hr denom ok

namespace Randomized

/-- All six supplied-packing cases and the four round problems use the
same accuracy multiplier. The smaller requests use one multiplier for
both choices of load. Each model assumes bounded-error SAT or NP
hardness in the corresponding clause of Conclusions. -/
theorem extensions :
    ∃ C G : ℕ,
      (∀ kind full, DSA.Hardness.Randomized.Conclusions Advice.encoding Advice.accuracy
        (Advice.Shaped.Separates kind full) C) ∧
      (∀ two contiguous, DSA.Hardness.Randomized.Conclusions encQuery Prod.fst
        (Round.Decision two contiguous (Round.gamma beta)) C) ∧
      (∀ full, DSA.Hardness.Randomized.Conclusions encQuery Prod.fst
        (GridProgram.Separates full) G) := by
  obtain ⟨_,L,p,h⟩ := arithmetic_source
  obtain ⟨G,grid⟩ := GridProgram.enhanced_call h
  refine ⟨multiplier L p beta,G,?_,fun two cont => (Round.decision_call two cont h).randomized,
    fun full => (grid full).randomized⟩
  intro kind full
  obtain ⟨_,prog⟩ := Advice.program kind full
  exact DSA.Hardness.Randomized.conclusions (Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1)
    (prog.poly h.time (multiplier L p beta)) (fun _ => rfl)
    (fun sep φ => Advice.Shaped.reduction prog h sep φ)

end Randomized
end DSA.Hardness.Wire
