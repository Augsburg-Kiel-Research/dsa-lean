/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFacts
public import DSA.Hardness.WireReduction
public import DSA.Hardness.WireAnswerQuery
public import DSA.Hardness.BitComposition

public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-!
## A lower bound for binary storage instances

The source gap and polynomial blowup determine a single multiplier.
It works for all separating languages, all powers strictly between
zero and one, and both approximation output formats.
-/

def GoodValue (v : Query → Ratio) : Prop :=
  ∀ x : Query, ∀ hx : Valid x, 0 < (v x).2 ∧
    ValueEstimate (read x.2.2 hx.proper) (1+1/(x.1 : ℝ)) (value (v x))

def GoodPlacement (y : Query → List Ratio) : Prop :=
  ∀ x : Query, ∀ hx : Valid x, (∀ v ∈ y x, 0 < v.2) ∧
    ∃ H, (read x.2.2 hx.proper).Approx (1+1/(x.1 : ℝ)) (placement x.2.2 (y x)) H

def NoQP : Prop :=
  ∃ (α : Type) (e : α ↪ List Bool) (A : Set α), A ∈ NP e ∧ A ∉ Bit.QP e

structure LowerBound (C : ℕ) : Prop where
  positive : 0 < C
  hard : ∀ {A : Set Query}, Separates A → NPHard encQuery A
  power : SH → ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {A : Set Query}, Separates A →
    ¬ DecidableInPowerExpTime A encQuery (scale C) δ

variable {C : ℕ} {δ : ℝ} {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

theorem lower_bound (h : GapMap f L p b) : LowerBound (multiplier L p b) := by
  have ht := poly_reduce (multiplier L p b) h.time
  refine ⟨Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1,?_,?_⟩
  · intro A sep
    exact CookLevin.SAT_npHard.trans ⟨_,ht,fun φ => (reduction h sep φ).2.1⟩
  · intro sh δ hδ hu A sep
    refine sh.not_decidableInPowerExpTime_of_linear_reduction (K := 4) hδ hu ht
      (fun φ _ => (reduction h sep φ).2.1) ?_
    intro φ width
    have le := (reduction h sep φ).2.2.2
    rw [inputSize_width width] at le
    omega

namespace LowerBound

variable (h : LowerBound C) {v : Query → Ratio} {y : Query → List Ratio}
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
  fun t => h.qp nq (separates_of_value good) (Bit.qp_decision t poly_valueTest)

theorem placement_qp (nq : NoQP) (good : GoodPlacement y) : y ∉ Bit.FQP encQuery encPlacement :=
  fun t => h.qp nq (separates_of_placement good) (Bit.qp_decision t poly_placementTest)

end LowerBound
end DSA.Hardness.Wire
