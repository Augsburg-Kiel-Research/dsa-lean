/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RandomizedTransfer
public import DSA.Hardness.WireHypothesesVariables

@[expose] public section

/-!
# Bounded-error lower bounds for the printed storage queries

The same multiplier works for estimates and placements on both the
basic family and the family of constant load. The solver's guarantee
is imposed only at valid queries in the selected family. A response
outside the success event can be processed arbitrarily.
-/

namespace DSA.Hardness.Wire.Randomized

open DSA.Hardness.Randomized
open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Triples ClauseInput Filter Asymptotics
open TimeTransfer (parameter denom scaled LogHard)

abbrev Budget (full : Bool) :=
  DSA.Hardness.Randomized.Budget encQuery Prod.fst (Variables.separates full)

abbrev Conclusions (full : Bool) :=
  DSA.Hardness.Randomized.Conclusions encQuery Prod.fst (Variables.separates full)

def Domain (full : Bool) (x : Query) : Prop :=
  if full then Fill.Valid x else Valid x ∧ Shape x.2.2 x.2.1

variable {full : Bool} {x : Query} {u : ℕ → ℝ}

theorem Domain.proper (h : Domain full x) : Proper x.2.2 := by
  cases full
  · exact (show Valid x ∧ _ from h).1.proper
  · exact (show Fill.Valid x from h).proper

theorem Domain.positive (h : Domain full x) : 0 < x.1 := by
  cases full
  · exact (show Valid x ∧ _ from h).1.positive
  · exact (show Fill.Valid x from h).positive

theorem separates {A : Set Query}
    (h : ∀ x : Query, ∀ hx : Domain full x,
      ((read x.2.2 hx.proper).Feasible x.2.1 → x ∈ A) ∧
      (x ∈ A → (read x.2.2 hx.proper).Feasible ((1+1/(x.1 : ℝ))*x.2.1))) :
    Variables.separates full A := by
  cases full
  · exact fun x hx s => h x ⟨hx,s⟩
  · exact h

private theorem conditional {α : Type} {p : ProbComp α} {H : Prop} {g : H → α → Prop}
    (hs : ∀ h : H, Success p (g h)) : Success p (fun y => ∀ h, g h y) := by
  by_cases h : H
  · exact (hs h).mono (fun y hy _ => hy)
  · unfold Success
    rw [(PMF.toOuterMeasure_apply_eq_one_iff (ProbComp.eval p) {y | ∀ h, g h y}).mpr
        (by intro y hy hg; exact (h hg).elim)]
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num

theorem value_budget {solve : Query → ProbComp Ratio}
    (time : Exp solve encQuery encRatio (u ∘ Prod.fst))
    (good : ∀ x : Query, ∀ hx : Domain full x, Success (solve x) (fun v =>
      0 < v.2 ∧ ValueEstimate (read x.2.2 hx.proper) (1+1/(x.1 : ℝ)) (value v))) :
    Budget full u := by
  refine ⟨_,_,_,_,_,time,poly_valueTest,fun x => conditional (good x),?_⟩
  intro f hf
  apply separates
  intro x hx
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := hf x hx
  have eq : valueTest x (f x) = true ↔ value (f x) ≤ (1+1/(x.1 : ℝ))*x.2.1 :=
    checkValue_iff hx.positive _ _ pos
  exact ⟨fun h => eq.mpr (bound _ h),fun h => ⟨y,fit.mono (eq.mp h)⟩⟩

theorem placement_budget {solve : Query → ProbComp (List Ratio)}
    (time : Exp solve encQuery encPlacement (u ∘ Prod.fst))
    (good : ∀ x : Query, ∀ hx : Domain full x, Success (solve x) (fun y =>
      (∀ v ∈ y, 0 < v.2) ∧ ∃ H, (read x.2.2 hx.proper).Approx
        (1+1/(x.1 : ℝ)) (placement x.2.2 y) H)) :
    Budget full u := by
  refine ⟨_,_,_,_,_,time,poly_placementTest,fun x => conditional (good x),?_⟩
  intro f hf
  apply separates
  intro x hx
  obtain ⟨pos,H,fit,bound⟩ := hf x hx
  have eq : placementTest x (f x) = true ↔ ∀ i, placement x.2.2 (f x) i +
      (read x.2.2 hx.proper).height i ≤ (1+1/(x.1 : ℝ))*x.2.1 := by
    simpa only [placementTest,read,Rat.cast_natCast] using
      checkPlacement_iff hx.positive x.2.1 x.2.2 (f x) pos
  exact ⟨fun h => eq.mpr (fun i => (fit.top i).trans (bound _ h)),
    fun h => ⟨_,by positivity,fit.bottom,eq.mp h,fit.sep⟩⟩

theorem conclusions {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) (full : Bool) : Conclusions full (multiplier L p b) := by
  have hc := Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1
  cases full
  · exact DSA.Hardness.Randomized.conclusions (D := BasicShape.Separates) (d := Prod.fst) hc
      (poly_reduce (multiplier L p b) h.time) (fun _ => rfl)
      (fun sep φ => (BasicShape.reduction h sep φ).2.2.1)
  · exact DSA.Hardness.Randomized.conclusions (D := Fill.Separates) (d := Prod.fst) hc
      (Fill.poly_reduce (multiplier L p b) h.time) (fun _ => rfl)
      (fun sep φ => (Fill.reduction h sep φ).2.1)

/-- The only hypotheses in the individual exclusions are the matching
bounded-error hardness assumptions for 3-SAT or NP. -/
theorem lower_bounds : ∃ C : ℕ, ∀ full : Bool, Conclusions full C := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,conclusions h⟩

abbrev variableTime := Decides (KSAT 3) encCNF (fun φ => φ.numVars)

/-- The logarithmic exclusion also holds if the hypothesis counts
only the occurring variables in the original width-three formula. -/
theorem variable_bounds :
    ∃ C : ℕ, 0 < C ∧ ∀ {a : ℝ}, 0 ≤ a → LogHard variableTime a →
      ∀ {u : ℕ → ℝ}, u =o[atTop] parameter C a → ∀ full : Bool, ¬ Budget full u := by
  obtain ⟨_,L,p,h⟩ := arithmetic_source
  let C := Variables.constant L p beta
  have pos : 0 < C := Nat.zero_lt_of_lt (multiplier_spec (L*9^p) (3*p) h.positive).1
  refine ⟨C,pos,?_⟩
  intro a ha hard u hu full budget
  obtain ⟨_,_,_,_,time,ht,he⟩ := budget.call
    (s := Variables.query full C _) (B := KSAT 3) (fun sep φ => Variables.correct h sep φ)
  have rate : (fun v => u (denom C (max 2 v))) =o[atTop] scaled a := by
    apply ((hu.comp_tendsto (TimeTransfer.tends pos)).trans_isBigO
      (TimeTransfer.log_est pos ha)).congr' _ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (2:ℕ)] with v hv
    rw [max_eq_right hv]
    rfl
  obtain ⟨T,dec,small⟩ := little_transfer (μ := fun φ => φ.numVars) (A := KSAT 3)
    (Variables.poly_query h.time full C) time ht he (fun _ => le_abs_self _) rate
  exact hard T dec small

end DSA.Hardness.Wire.Randomized
