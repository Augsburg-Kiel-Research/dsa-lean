/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridTight
public import DSA.Hardness.WireBasicShapeResults
public import DSA.Hardness.WireAdviceHalves
public import DSA.Hardness.WireAdviceShape

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram

variable {full : Bool}

theorem Family.positive {x : Query} (h : Family full x) : 0 < x.1 := by
  cases full
  · exact h.1.1.positive
  · exact h.1.positive

theorem tests_value {v : Query → Ratio}
    (good : ∀ x : Query, Family full x → ∀ hp : Proper x.2.2, 0 < (v x).2 ∧
      ValueEstimate (read x.2.2 hp) (1+1/(x.1 : ℝ)) (value (v x))) :
    TestsFor (Separates full) encRatio v := by
  refine ⟨_,poly_valueTest,?_⟩
  intro x hx hp
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := good x hx hp
  have eq : valueTest x (v x) = true ↔ value (v x) ≤ (1+1/(x.1 : ℝ))*x.2.1 :=
    checkValue_iff hx.positive _ _ pos
  exact ⟨fun h => eq.mpr (bound _ h),fun h => ⟨y,fit.mono (eq.mp h)⟩⟩

theorem tests_placement {y : Query → List Ratio}
    (good : ∀ x : Query, Family full x → ∀ hp : Proper x.2.2, (∀ v ∈ y x, 0 < v.2) ∧
      ∃ H, (read x.2.2 hp).Approx (1+1/(x.1 : ℝ)) (placement x.2.2 (y x)) H) :
    TestsFor (Separates full) encPlacement y := by
  refine ⟨_,poly_placementTest,?_⟩
  intro x hx hp
  obtain ⟨pos,H,fit,bound⟩ := good x hx hp
  have eq : placementTest x (y x) = true ↔ ∀ i, placement x.2.2 (y x) i +
      (read x.2.2 hp).height i ≤ (1+1/(x.1 : ℝ))*x.2.1 := by
    simpa only [placementTest,read,Rat.cast_natCast] using
      checkPlacement_iff hx.positive x.2.1 x.2.2 (y x) pos
  constructor
  · intro h
    exact eq.mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.2.2 (y x),?_,fit.bottom,eq.mp h,fit.sep⟩
    positivity

theorem smaller_requests : ∃ C, ∀ full, Transfer.Conclusions (Separates full) C := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact enhanced_conclusions h

end GridProgram

/-- A common accuracy scale works for the basic and filled families,
all six supplied-packing cases, and the two capacity restrictions. -/
structure Common (C : ℕ) : Prop where
  basic : Conclusions C
  shape : BasicShape.Conclusions C
  filled : Transfer.Conclusions Fill.Separates C
  advice : ∀ kind full, Advice.Bounds kind full C
  shapedAdvice : ∀ kind full, Advice.Shaped.Bounds kind full C
  rounds : ∀ two : Bool, Transfer.Conclusions (Round.Separates two) C

theorem common_of_gap {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) : Common (multiplier L p b) := by
  refine ⟨conclusions h,BasicShape.conclusions h,Fill.conclusions h,?_,Advice.Shaped.of_gap h,fun two =>
    Round.conclusions two h⟩
  intro kind full
  obtain ⟨_,prog⟩ := Advice.program kind full
  exact prog.bounds h

end DSA.Hardness.Wire
