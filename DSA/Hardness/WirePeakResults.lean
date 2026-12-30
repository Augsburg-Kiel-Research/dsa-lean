/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePeakGrid
public import DSA.Hardness.WirePeakThree
public import DSA.Hardness.WireGap

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace PeakProblem

/-- On both hard families the peak and the accuracy may be omitted
from the input. All occurrences are kept in the same list order. -/
def ListHard (D : ℕ → Finset ℕ → Prop) (cut : ℕ → ℝ) : Prop :=
  ∀ A : Set (List Job), (∀ s (K : ℕ), ∀ h : Proper s, 2 ≤ K → (read s h).peak = K →
    D K (palette s) →
    ((read s h).Feasible K → s ∈ A) ∧
    ((∀ H, (read s h).Feasible H → cut K ≤ H) → s ∉ A)) →
    NPHard encStorage A

variable {D : ℕ → Finset ℕ → Prop} {cut : ℕ → ℝ} {q : ℕ}

theorem Reduction.lists (r : Reduction D cut q) : ListHard D cut := by
  intro A sep
  have hard := r.bounds.1 {x | x.2.2 ∈ A} (fun x => sep x.2.2 x.2.1)
  have time : ComputableInPolyTime (fun x : Query => x.2.2) encQuery encStorage :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact hard.trans ⟨_,time,fun _ => Iff.rfl⟩

/-- No algorithm is needed on intermediate heights. The peak bounds
use exactly the same logarithmic exponent as the source reduction. -/
def Conclusion (D : ℕ → Finset ℕ → Prop) (cut : ℕ → ℝ) (q : ℕ) :=
  Reduction D cut q ∧ ListHard D cut ∧ SharpRate (PeakBudget (separates D cut)) 1 q

theorem Reduction.conclusion (r : Reduction D cut q) : Conclusion D cut q :=
  ⟨r,r.lists,r.bounds.2⟩

def Pair (q : ℕ) :=
  (∃ c : ℝ, 0 < c ∧ Conclusion threeHeights (sqrtCut c) q) ∧
  (∃ c : ℝ, 0 < c ∧ Conclusion smallHeights (logCut c) q)

theorem both (source : NearSource q) : Pair q := by
  obtain ⟨_,_,_,_,h,near⟩ := source
  obtain ⟨c,hc,r⟩ := three_peak h near
  obtain ⟨e,he,s⟩ := small_peak h near
  exact ⟨⟨c,hc,r.conclusion⟩,⟨e,he,s.conclusion⟩⟩

end PeakProblem
end DSA.Hardness.Wire
