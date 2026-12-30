/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGap
public import DSA.Hardness.WireTransfer

@[expose] public section

/-!
# Approximation on the basic family with all size restrictions

The solver's guarantee is required only on valid queries satisfying
the job count, horizon, palette and height bounds in `Wire.Shape`.
The same comparisons and accuracy denominator suffice on this domain.
-/

namespace DSA.Hardness.Wire.BasicShape
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def Separates (A : Set Query) : Prop :=
  ∀ x : Query, ∀ hx : Valid x, Shape x.2.2 x.2.1 →
    ((read x.2.2 hx.proper).Feasible x.2.1 → x ∈ A) ∧
    (x ∈ A → (read x.2.2 hx.proper).Feasible ((1+1/(x.1 : ℝ))*x.2.1))

abbrev Budget := Transfer.Budget Separates
abbrev Conclusions := Transfer.Conclusions Separates

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

/-- Extend the language by the exact yes instances to apply the original
reduction. This extension agrees with the given language on every query
produced by the reduction. No machine needs to decide the extension. -/
theorem reduction (h : GapMap f L p b) {A : Set Query} (sep : Separates A) (φ : CNF ℕ) :
    let C := multiplier L p b
    let x := reduce f C φ
    Valid x ∧ Shape x.2.2 x.2.1 ∧ (φ.Satisfiable ↔ x ∈ A) ∧
      inputSize φ ≤ scale C x ∧ scale C x < 2*inputSize φ := by
  intro C x
  let B : Set Query := {z | (Shape z.2.2 z.2.1 ∧ z ∈ A) ∨
    ∃ hz : Valid z, (read z.2.2 hz.proper).Feasible z.2.1}
  have full : Wire.Separates B := by
    intro z hz
    refine ⟨fun fit => .inr ⟨hz,fit⟩,?_⟩
    rintro (⟨s,a⟩ | ⟨_,y,fit⟩)
    · exact (sep z hz s).2 a
    · exact ⟨y,fit.mono (le_mul_of_one_le_left fit.nonneg (le_add_of_nonneg_right
        (by positivity)))⟩
  obtain ⟨valid,eq,bounds⟩ := Wire.reduction h full φ
  have s : Shape x.2.2 x.2.1 := shape_schedule (f φ)
  refine ⟨valid,s,eq.trans ⟨?_,fun a => .inl ⟨s,a⟩⟩,bounds⟩
  rintro (⟨_,a⟩ | ⟨_,fit⟩)
  · exact a
  · exact (sep x valid s).1 fit

theorem conclusions (h : GapMap f L p b) : Conclusions (multiplier L p b) :=
  Transfer.conclusions (D := Separates) (Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1)
    (poly_reduce (multiplier L p b) h.time) (fun _ => rfl) (fun sep φ => (reduction h sep φ).2.2.1)

def GoodValue (v : Query → Ratio) : Prop :=
  ∀ x : Query, ∀ hx : Valid x, Shape x.2.2 x.2.1 → 0 < (v x).2 ∧
    ValueEstimate (read x.2.2 hx.proper) (1+1/(x.1 : ℝ)) (value (v x))

def GoodPlacement (y : Query → List Ratio) : Prop :=
  ∀ x : Query, ∀ hx : Valid x, Shape x.2.2 x.2.1 → (∀ v ∈ y x, 0 < v.2) ∧
    ∃ H, (read x.2.2 hx.proper).Approx (1+1/(x.1 : ℝ)) (placement x.2.2 (y x)) H

variable {v : Query → Ratio} {y : Query → List Ratio} {u : ℕ → ℝ}

theorem separates_of_value (good : GoodValue v) : Separates (valueLanguage v) := by
  intro x hx s
  obtain ⟨pos,⟨z,fit⟩,bound⟩ := good x hx s
  exact ⟨fun h => (valueTest_iff hx pos).mpr (bound _ h),
    fun h => ⟨z,fit.mono ((valueTest_iff hx pos).mp h)⟩⟩

theorem separates_of_placement (good : GoodPlacement y) : Separates (placementLanguage y) := by
  intro x hx s
  obtain ⟨pos,H,fit,bound⟩ := good x hx s
  constructor
  · intro h
    exact (placementTest_iff hx pos).mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.2.2 (y x),?_,fit.bottom,(placementTest_iff hx pos).mp h,fit.sep⟩
    positivity

/-- Applies to each of the four running-time exclusions in `Conclusions`. -/
theorem no_value (excluded : ¬ Budget u) (good : GoodValue v) :
    ¬ Bit.Exp v encQuery encRatio (u ∘ Prod.fst) :=
  fun time => excluded ⟨_,_,_,⟨_,poly_valueTest,separates_of_value good⟩,time⟩

theorem no_placement (excluded : ¬ Budget u) (good : GoodPlacement y) :
    ¬ Bit.Exp y encQuery encPlacement (u ∘ Prod.fst) :=
  fun time => excluded ⟨_,_,_,⟨_,poly_placementTest,separates_of_placement good⟩,time⟩

variable {C : ℕ} {δ : ℝ} (h : Conclusions C)
include h

theorem value_power (sh : SH) (hl : 0 < δ) (hu : δ < 1) (good : GoodValue v) :
    ¬ ComputableInPowerExpTime v encQuery encRatio (scale C) δ :=
  fun t => h.power sh hl hu (separates_of_value good) (Bit.power_decision t poly_valueTest)

theorem placement_power (sh : SH) (hl : 0 < δ) (hu : δ < 1) (good : GoodPlacement y) :
    ¬ ComputableInPowerExpTime y encQuery encPlacement (scale C) δ :=
  fun t => h.power sh hl hu (separates_of_placement good) (Bit.power_decision t poly_placementTest)

theorem qp (nq : NoQP) {A : Set Query} (sep : Separates A) : A ∉ Bit.QP encQuery := by
  obtain ⟨α,e,B,np,hard⟩ := nq
  obtain ⟨r,hr,he⟩ := h.hard sep e B np
  exact fun t => hard (Bit.qp_reduction hr he t)

theorem value_qp (nq : NoQP) (good : GoodValue v) : v ∉ Bit.FQP encQuery encRatio :=
  fun t => qp h nq (separates_of_value good) (Bit.qp_decision t poly_valueTest)

theorem placement_qp (nq : NoQP) (good : GoodPlacement y) : y ∉ Bit.FQP encQuery encPlacement :=
  fun t => qp h nq (separates_of_placement good) (Bit.qp_decision t poly_placementTest)

end DSA.Hardness.Wire.BasicShape
