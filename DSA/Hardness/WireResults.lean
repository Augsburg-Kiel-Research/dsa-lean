/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGap
public import DSA.Hardness.WireRoundsTransfer
public import DSA.Hardness.WireFillRates
public import DSA.Hardness.WireGridTransfer
public import DSA.Hardness.SourcePCP

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


/-!
## End-to-end lower bounds

The polynomial-size arithmetic PCP suffices here. In particular
there is no gap conjecture, bounded-occurrence hypothesis or
running-time assumption on an auxiliary reduction.
-/

theorem sat_gap :
    ∃ (c : ℝ) (r : CNF ℕ → List Job), 0 < c ∧
      ComputableInPolyTime r encCNF encStorage ∧ ∀ φ : CNF ℕ, ∃ K : ℕ,
        Gap c φ.Satisfiable (r φ) K ∧ Shape (r φ) K := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact storage_gap h

/-- Different separating tests, including the two approximation
output formats, may use different machines. One constant suffices
for the basic family, constant load and both capacity bounds. -/
theorem main :
    ∃ C : ℕ, Conclusions C ∧ Transfer.Conclusions Fill.Separates C ∧
      ∀ two : Bool, Transfer.Conclusions (Round.Separates two) C := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,conclusions h,Fill.conclusions h,fun two => Round.conclusions two h⟩

theorem smaller_heights :
    (∃ C, Transfer.Conclusions (SeparatesOn GridProgram.smallPalette) C) ∧
    (∃ C, Transfer.Conclusions (SeparatesOn GridProgram.largePalette) C) := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨GridProgram.small_conclusions h,GridProgram.large_conclusions h⟩

/-- The gap itself already implies NP-hardness on a list of
requests with binary entries. The solver receives no extra fields. -/
theorem np_hard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set (List Job),
      (∀ s K, Shape s K → ∀ hs : Proper s, (read s hs).peak = K → 2 ≤ K →
        ((read s hs).Feasible K → s ∈ A) ∧
        ((∀ H, (read s hs).Feasible H → (1+c/(Real.log K / Real.log 2))*K ≤ H) → s ∉ A)) →
      NPHard encStorage A := by
  obtain ⟨c,r,hc,hr,gap⟩ := sat_gap
  refine ⟨c,hc,fun A h => CookLevin.SAT_npHard.trans ⟨r,hr,?_⟩⟩
  intro φ
  obtain ⟨K,g,s⟩ := gap φ
  obtain ⟨hy,hn⟩ := h _ _ s g.proper g.peak g.low
  exact ⟨fun y => hy (g.yes y),fun a => by
    by_contra no
    exact hn (g.no no) a⟩

open Asymptotics Filter

theorem sublinear_heights (hyp : SH) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (small : g =o[atTop] (fun k : ℕ => (k : ℝ))) :
    ∃ k : ℕ, ∀ u, u =O[atTop] TimeTransfer.power (g k) →
      ¬ RestrictedBudget (fun H => H.card ≤ k) u := by
  obtain ⟨_,result,_,_⟩ := main
  exact result.heights hyp g hg small

theorem approximation (hyp : SH) :
    ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ u, u =O[atTop] TimeTransfer.shRate C δ →
      ¬ Budget u := by
  obtain ⟨C,result,_,_⟩ := main
  exact ⟨C,result.positive,fun _ lo hi _ hu => result.approximation hyp lo hi hu⟩

end DSA.Hardness.Wire
