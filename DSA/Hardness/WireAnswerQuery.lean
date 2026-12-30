/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAnswer
public import DSA.Hardness.WireEncoding
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From rational answers to the separating language

Both decision procedures are total on binary data. A solver need
only meet its specification on valid queries. Feasibility of a
placement ensures separation, leaving just the top checks for the
height decision.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

def valueTest (x : Query) (v : Ratio) : Bool := checkValue x.1 x.2.1 v

def placementTest (x : Query) (y : List Ratio) : Bool :=
  checkPlacement x.1 x.2.1 x.2.2 y

theorem poly_valueTest :
    ComputableInPolyTime (fun z : Query × Ratio => valueTest z.1 z.2)
      (encProd encQuery encRatio) encBool := by
  have x := fst encQuery encRatio
  exact poly_checkValue x.fst' x.snd'.fst' (snd encQuery encRatio)

theorem poly_placementTest :
    ComputableInPolyTime (fun z : Query × List Ratio => placementTest z.1 z.2)
      (encProd encQuery encPlacement) encBool := by
  have x := fst encQuery encPlacement
  exact poly_checkPlacement x.fst' x.snd'.fst' x.snd'.snd' (snd encQuery encPlacement)

variable {x : Query}

theorem valueTest_iff (hx : Valid x) {v : Ratio} (hv : 0 < v.2) :
    valueTest x v = true ↔ value v ≤ (1+1/(x.1 : ℝ))*x.2.1 :=
  checkValue_iff hx.positive _ _ hv

theorem placementTest_iff (hx : Valid x) {y : List Ratio} (hy : ∀ v ∈ y, 0 < v.2) :
    placementTest x y = true ↔
      ∀ i, placement x.2.2 y i + (read x.2.2 hx.proper).height i ≤ (1+1/(x.1 : ℝ))*x.2.1 := by
  simpa only [placementTest,read,Rat.cast_natCast] using
    checkPlacement_iff hx.positive x.2.1 x.2.2 y hy

def valueLanguage (f : Query → Ratio) : Set Query := {x | valueTest x (f x) = true}

def placementLanguage (f : Query → List Ratio) : Set Query := {x | placementTest x (f x) = true}

/-- A feasible upper estimate with an approximation guarantee gives
the two required implications at the peak and the target height. -/
theorem separates_of_value {f : Query → Ratio}
    (good : ∀ x : Query, ∀ hx : Valid x,
      0 < (f x).2 ∧ (read x.2.2 hx.proper).Feasible (value (f x)) ∧
      ∀ H, (read x.2.2 hx.proper).Feasible H → value (f x) ≤ (1+1/(x.1 : ℝ))*H) :
    Separates (valueLanguage f) := by
  intro x hx
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := good x hx
  exact ⟨fun h => (valueTest_iff hx pos).mpr (bound _ h),
    fun h => ⟨y,fit.mono ((valueTest_iff hx pos).mp h)⟩⟩

/-- The placement itself supplies the witness in the accepting case.
The height claimed by the solver need not be included in the answer. -/
theorem separates_of_placement {f : Query → List Ratio}
    (good : ∀ x : Query, ∀ hx : Valid x,
      (∀ v ∈ f x, 0 < v.2) ∧ ∃ H, (read x.2.2 hx.proper).Approx
        (1+1/(x.1 : ℝ)) (placement x.2.2 (f x)) H) :
    Separates (placementLanguage f) := by
  intro x hx
  obtain ⟨pos,H,fit,bound⟩ := good x hx
  constructor
  · intro h
    exact (placementTest_iff hx pos).mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.2.2 (f x),?_,fit.bottom,(placementTest_iff hx pos).mp h,fit.sep⟩
    positivity

theorem poly_valueLanguage {f : Query → Ratio}
    (hf : ComputableInPolyTime f encQuery encRatio) :
    ComputableInPolyTime (fun x => valueTest x (f x)) encQuery encBool :=
  poly_valueTest.comp (id'.prod hf)

theorem poly_placementLanguage {f : Query → List Ratio}
    (hf : ComputableInPolyTime f encQuery encPlacement) :
    ComputableInPolyTime (fun x => placementTest x (f x)) encQuery encBool :=
  poly_placementTest.comp (id'.prod hf)

end DSA.Hardness.Wire
