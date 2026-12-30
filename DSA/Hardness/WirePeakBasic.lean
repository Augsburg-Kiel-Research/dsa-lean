/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePeakResults

@[expose] public section

/-!
# Peak decision on the basic family

The comparison uses the full logarithmic gap. At heights strictly
between its endpoints the algorithm may answer either way. The extra
logarithm in the size bound comes from the scale of the basic tests.
-/

namespace DSA.Hardness.Wire.PeakProblem
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def basicSeparates (c : ℝ) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ hx : Valid x, Shape x.2.2 x.2.1 →
    ((read x.2.2 hx.proper).Feasible x.2.1 → x ∈ A) ∧
    ((∀ H, (read x.2.2 hx.proper).Feasible H → logCut c x.2.1 ≤ H) → x ∉ A)

def BasicListHard (c : ℝ) : Prop :=
  ∀ A : Set (List Job), (∀ s (K : ℕ), ∀ h : Proper s, 2 ≤ K → (read s h).peak = K →
    Shape s K →
    ((read s h).Feasible K → s ∈ A) ∧
    ((∀ H, (read s h).Feasible H → logCut c K ≤ H) → s ∉ A)) →
    NPHard encStorage A

def BasicReduction (c : ℝ) (q : ℕ) : Prop :=
  ∃ r : CNF ℕ → Query, ComputableInPolyTime r encCNF encQuery ∧
    (∀ φ, Valid (r φ) ∧ Shape (r φ).2.2 (r φ).2.1 ∧
      Gap c φ.Satisfiable (r φ).2.2 (r φ).2.1) ∧
    ∃ B : ℕ, 0 < B ∧ ∀ φ,
      (r φ).2.1 ≤ B*inputSize φ*(Nat.clog 2 (inputSize φ))^(q+1)

variable {c : ℝ} {q : ℕ}

theorem basic_reduction {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) (near : Near f q) : BasicReduction (coefficient b) q := by
  let C := multiplier L p b
  obtain ⟨B,hB,size⟩ := near.peak C
  refine ⟨reduce f C,poly_reduce C h.time,?_,B,hB,fun φ => by simpa only [pow_one] using size φ⟩
  intro φ
  have call := (h.call φ).2.2.2.2
  exact ⟨(schedule_correct (f φ)).valid (dimensions _) call.positive call.peak_bound,
    shape_schedule (f φ),schedule_gap h φ⟩

theorem BasicReduction.bounds (r : BasicReduction c q) :
    (∀ A : Set Query, basicSeparates c A → NPHard encQuery A) ∧
    SharpRate (PeakBudget (basicSeparates c)) 1 (q+1) := by
  obtain ⟨f,hf,g,B,hB,size⟩ := r
  have correct {A : Set Query} (sep : basicSeparates c A) (φ : CNF ℕ) :
      φ ∈ SAT ↔ f φ ∈ A := by
    obtain ⟨hx,shape,gap⟩ := g φ
    obtain ⟨yes,no⟩ := sep _ hx shape
    exact ⟨fun h => yes (gap.yes h),fun acc => by
      by_contra neg
      exact no (gap.no neg) acc⟩
  constructor
  · intro A sep
    exact CookLevin.SAT_npHard.trans ⟨f,hf,correct sep⟩
  · apply ImageBound.sharpRate _ (by decide)
    exact ⟨f,hf,fun _ sep => ⟨correct sep,B,hB,fun φ => by simpa only [pow_one] using size φ⟩⟩

theorem BasicReduction.lists (r : BasicReduction c q) : BasicListHard c := by
  intro A sep
  have hard := r.bounds.1 {x | x.2.2 ∈ A}
    (fun x hx => sep x.2.2 x.2.1 hx.proper hx.low hx.peak)
  have time : ComputableInPolyTime (fun x : Query => x.2.2) encQuery encStorage :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact hard.trans ⟨_,time,fun _ => Iff.rfl⟩

/-- One positive gap constant works for the reduction, bare-list
NP-hardness and both time exclusions with the exact peak supplied. -/
def Basic (q : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ BasicReduction c q ∧ BasicListHard c ∧
    SharpRate (PeakBudget (basicSeparates c)) 1 (q+1)

theorem basic (source : NearSource q) : Basic q := by
  obtain ⟨_,_,_,_,h,near⟩ := source
  have r := basic_reduction h near
  exact ⟨_,coefficient_pos (Rat.cast_pos.mpr h.positive),r,r.lists,r.bounds.2⟩

end DSA.Hardness.Wire.PeakProblem
