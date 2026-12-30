/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePeakBasic
import all DSA.Hardness.WireFillNear

@[expose] public section

/-!
# Peak decision at constant load

Unit jobs fill every slot up to the peak. The full logarithmic gap
survives with its original coefficient, including on unsatisfiable
inputs. The time bound charges the length of the filled binary list.
-/

namespace DSA.Hardness.Wire.PeakProblem
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def filledSeparates (c : ℝ) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ hx : Fill.Valid x,
    ((read x.2.2 hx.proper).Feasible x.2.1 → x ∈ A) ∧
    ((∀ H, (read x.2.2 hx.proper).Feasible H → logCut c x.2.1 ≤ H) → x ∉ A)

/-- A bare-list solver sees neither the accuracy parameter nor the peak. -/
def FilledListHard (c : ℝ) : Prop :=
  ∀ A : Set (List Job), filledSeparates c {x | x.2.2 ∈ A} → NPHard encStorage A

def FilledReduction (c : ℝ) (q : ℕ) : Prop :=
  ∃ r : CNF ℕ → Query, ComputableInPolyTime r encCNF encQuery ∧
    (∀ φ, Fill.Valid (r φ) ∧ Gap c φ.Satisfiable (r φ).2.2 (r φ).2.1) ∧
    ∃ B : ℕ, 0 < B ∧ ∀ φ,
      (r φ).2.1 ≤ B*inputSize φ*(Nat.clog 2 (inputSize φ))^(q+1)

variable {c : ℝ} {q : ℕ}

theorem filled_reduction {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) (near : Near f q) : FilledReduction (coefficient b) q := by
  let C := multiplier L p b
  obtain ⟨B,hB,size⟩ := Fill.peak_bound near
  refine ⟨Fill.reduce f C,Fill.poly_reduce C h.time,?_,B,hB,fun φ => ?_⟩
  · intro φ
    have call := (h.call φ).2.2.2.2
    have valid := Fill.schedule_valid (f φ) call.positive call.peak_bound
    have eq := Fill.feasible (f φ) valid.proper
    have g := h.gap φ
    refine ⟨valid,valid.proper,valid.peak,valid.low,?_,?_⟩
    · intro yes
      obtain ⟨_,fit⟩ := g.accept yes
      exact (eq _).mpr ⟨_,fit⟩
    · intro no H fit
      exact g.reject no H ((eq _).mp fit)
  · change ClauseInput.peak (f φ) ≤ _
    simpa only [pow_one] using size φ

theorem FilledReduction.bounds (r : FilledReduction c q) :
    (∀ A : Set Query, filledSeparates c A → NPHard encQuery A) ∧
    SharpRate (PeakBudget (filledSeparates c)) 1 (q+1) := by
  obtain ⟨f,hf,g,B,hB,size⟩ := r
  have correct {A : Set Query} (sep : filledSeparates c A) (φ : CNF ℕ) :
      φ ∈ SAT ↔ f φ ∈ A := by
    obtain ⟨hx,gap⟩ := g φ
    obtain ⟨yes,no⟩ := sep _ hx
    exact ⟨fun h => yes (gap.yes h),fun acc => by
      by_contra neg
      exact no (gap.no neg) acc⟩
  constructor
  · intro A sep
    exact CookLevin.SAT_npHard.trans ⟨f,hf,correct sep⟩
  · apply ImageBound.sharpRate _ (by decide)
    exact ⟨f,hf,fun _ sep => ⟨correct sep,B,hB,fun φ => by simpa only [pow_one] using size φ⟩⟩

theorem FilledReduction.lists (r : FilledReduction c q) : FilledListHard c := by
  intro A sep
  have time : ComputableInPolyTime (fun x : Query => x.2.2) encQuery encStorage :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact (r.bounds.1 _ sep).trans ⟨_,time,fun _ => Iff.rfl⟩

def Filled (q : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ FilledReduction c q ∧ FilledListHard c ∧
    SharpRate (PeakBudget (filledSeparates c)) 1 (q+1)

/-- The same source and gap constant work before and after filling. -/
theorem basic_and_filled (source : NearSource q) :
    ∃ c : ℝ, 0 < c ∧ BasicReduction c q ∧ FilledReduction c q := by
  obtain ⟨_,_,_,_,h,near⟩ := source
  exact ⟨_,coefficient_pos (Rat.cast_pos.mpr h.positive),basic_reduction h near,
    filled_reduction h near⟩

theorem filled (source : NearSource q) : Filled q := by
  obtain ⟨c,hc,_,r⟩ := basic_and_filled source
  exact ⟨c,hc,r,r.lists,r.bounds.2⟩

end DSA.Hardness.Wire.PeakProblem
