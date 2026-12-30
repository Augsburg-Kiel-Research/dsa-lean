/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireRandomizedNear
public import DSA.Hardness.WireFinal
public import DSA.Hardness.RandomizedTapes

@[expose] public section

/-!
# Bounded-error peak decision problems

The five promise reductions have the same quantitative consequences
under the corresponding randomized SAT hypotheses. The basic and
constant-load families share their gap constant. The three- and
four-height families share another.
-/

namespace DSA.Hardness.Wire.Randomized
open DSA.Hardness.Randomized
open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Triples ClauseInput PeakProblem

/-- A direct decision algorithm is an instance of the solver model
with the output bit itself as the polynomial-time answer test. -/
theorem decision_budget {u : ℕ → ℝ} {ν : Query → ℕ} {sep : Set Query → Prop}
    {solve : Query → ProbComp Bool} {good : Query → Bool → Prop}
    (time : Exp solve encQuery encBool (u ∘ ν))
    (ok : ∀ x, Success (solve x) (good x))
    (correct : ∀ f : Query → Bool, (∀ x, good x (f x)) → sep {x | f x = true}) :
    MeasuredBudget sep ν u :=
  ⟨_,_,_,_,_,time,ComputableInPolyTime.snd _ _,ok,correct⟩

variable {c : ℝ} {q : ℕ}

theorem peak_basic (r : BasicReduction c q) :
    SharpRate (PeakBudget (basicSeparates c)) 1 (q+1) := by
  obtain ⟨f,hf,g,B,hB,size⟩ := r
  have correct {A : Set Query} (sep : basicSeparates c A) (φ : CNF ℕ) :
      φ ∈ SAT ↔ f φ ∈ A := by
    obtain ⟨hx,shape,gap⟩ := g φ
    obtain ⟨yes,no⟩ := sep _ hx shape
    exact ⟨fun h => yes (gap.yes h),fun acc => by
      by_contra neg
      exact no (gap.no neg) acc⟩
  apply sharpRate _ (by decide)
  exact ⟨f,hf,fun _ sep => ⟨correct sep,B,hB,fun φ => by rw [pow_one]; exact size φ⟩⟩

theorem peak_filled (r : FilledReduction c q) :
    SharpRate (PeakBudget (filledSeparates c)) 1 (q+1) := by
  obtain ⟨f,hf,g,B,hB,size⟩ := r
  have correct {A : Set Query} (sep : filledSeparates c A) (φ : CNF ℕ) :
      φ ∈ SAT ↔ f φ ∈ A := by
    obtain ⟨hx,gap⟩ := g φ
    obtain ⟨yes,no⟩ := sep _ hx
    exact ⟨fun h => yes (gap.yes h),fun acc => by
      by_contra neg
      exact no (gap.no neg) acc⟩
  apply sharpRate _ (by decide)
  exact ⟨f,hf,fun _ sep => ⟨correct sep,B,hB,fun φ => by rw [pow_one]; exact size φ⟩⟩

theorem peak_reduced {D : ℕ → Finset ℕ → Prop} {cut : ℕ → ℝ} (r : Reduction D cut q) :
    SharpRate (PeakBudget (PeakProblem.separates D cut)) 1 q := by
  obtain ⟨f,hf,g,B,hB,h⟩ := r
  apply sharpRate _ (by decide)
  exact ⟨f,hf,fun _ sep => ⟨fun φ => (g φ).correct sep,B,hB,fun φ => by
    rw [pow_one]; exact h φ⟩⟩

theorem peak_three_four (source : NearSource q) :
    ∃ c : ℝ, 0 < c ∧
      SharpRate (PeakBudget (PeakProblem.separates threeHeights (sqrtCut c))) 1 q ∧
      SharpRate (PeakBudget (fourSeparates c)) 1 q := by
  obtain ⟨c,hc,r,i⟩ := four_image source
  exact ⟨c,hc,peak_reduced r,sharpRate i (by decide)⟩

structure Decisions (q : ℕ) : Prop where
  basic : ∃ c : ℝ, 0 < c ∧ SharpRate (PeakBudget (basicSeparates c)) 1 (q+1) ∧
      SharpRate (PeakBudget (filledSeparates c)) 1 (q+1)
  grid : ∃ c : ℝ, 0 < c ∧
      SharpRate (PeakBudget (PeakProblem.separates smallHeights (logCut c))) 1 q
  fixed : ∃ c : ℝ, 0 < c ∧
      SharpRate (PeakBudget (PeakProblem.separates threeHeights (sqrtCut c))) 1 q ∧
      SharpRate (PeakBudget (fourSeparates c)) 1 q

theorem decisions (source : NearSource q) : Decisions q := by
  obtain ⟨c,hc,b,f⟩ := basic_and_filled source
  refine ⟨⟨c,hc,peak_basic b,peak_filled f⟩,?_,peak_three_four source⟩
  obtain ⟨_,_,_,_,gap,near⟩ := source
  obtain ⟨e,he,r⟩ := small_peak gap near
  exact ⟨e,he,peak_reduced r⟩

theorem sharp_of_sat : ∃ q, Sharp q ∧ Decisions q := by
  obtain ⟨q,h⟩ := near_source
  exact ⟨q,sharp h,decisions h⟩

end DSA.Hardness.Wire.Randomized
