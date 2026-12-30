/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Trimming

@[expose] public section

/-!
## Eligibility of the two colors

Even positions are red. The two outside ends of the strip are protected.
A red position can be tested before trimming. A blue position needs
successful tests of both red neighbors, including neighbors that were
themselves trimmed.
-/

namespace DSA.Hardness.Trimming
open Finset

variable (A : Finset ℕ) (N : ℕ)

def redTests : Finset ℕ :=
  A.filter (fun p => p%2 = 0 ∧ p ∉ left A {0} ∧ p ∉ right A {N-1})

def blueTests (fr : Finset ℕ) : Finset ℕ :=
  (cut (trim A {0} {N-1}) fr 1).filter (fun p => p%2 = 1)

variable {A N} {p : ℕ} {fr fb : Finset ℕ}

private theorem neighbors (hp : p ∈ A) (hl : p ∉ left A {0})
    (hr : p ∉ right A {N-1}) :
    (p = 0 ∨ p-1 ∈ A) ∧ (p = N-1 ∨ p+1 ∈ A) := by
  constructor
  · by_contra! h
    exact hl (mem_filter.mpr ⟨hp, by simpa using h.1, .inr h.2⟩)
  · by_contra! h
    exact hr (mem_filter.mpr ⟨hp, by simpa using h.1, h.2⟩)

/-- Each red test has a neighbor or the strip boundary on either side. -/
theorem mem_redTests (hp : p ∈ redTests A N) :
    p ∈ A ∧ p%2 = 0 ∧ (p = 0 ∨ p-1 ∈ A) ∧ (p = N-1 ∨ p+1 ∈ A) := by
  obtain ⟨ha, he, hl, hr⟩ := mem_filter.mp hp
  exact ⟨ha, he, neighbors ha hl hr⟩

/-- Trimming two positions at an exposed end ensures that both neighbors
of a tested blue position were eligible for red tests. Cutting radius
one around each red failure ensures that both passed. -/
theorem mem_blueTests (hA : A ⊆ range N) (hN : N%2 = 1) (hp : p ∈ blueTests A N fr) :
    p ∈ A ∧ p%2 = 1 ∧ 0 < p ∧ p+1 < N ∧
    p-1 ∈ redTests A N \ fr ∧ p+1 ∈ redTests A N \ fr := by
  obtain ⟨hc, ho⟩ := mem_filter.mp hp
  obtain ⟨ht, hf⟩ := mem_sdiff.mp hc
  obtain ⟨ha, hl, hl', hr, hr'⟩ := mem_filter.mp ht
  have hb := mem_range.mp (hA ha)
  have hpos : 0 < p := by omega
  have htop : p+1 < N := by omega
  obtain ⟨hleft, hright⟩ := neighbors ha hl hr
  have h₁ := hleft.resolve_left (by omega)
  have h₂ := hright.resolve_left (by omega)
  have safe (i : ℕ) (hi : i-1 ≤ p ∧ p < i+1+1) : i ∉ fr := by
    intro he
    exact hf (mem_biUnion.mpr ⟨i, he, mem_Ico.mpr hi⟩)
  refine ⟨ha, ho, hpos, htop, mem_sdiff.mpr ⟨?_, safe _ (by omega)⟩,
    mem_sdiff.mpr ⟨?_, safe _ (by omega)⟩⟩
  · refine mem_filter.mpr ⟨h₁, by omega, hl'.resolve_left (by omega), ?_⟩
    intro he
    exact (mem_filter.mp he).2.2 (by rw [Nat.sub_add_cancel hpos]; exact ha)
  · refine mem_filter.mpr ⟨h₂, by omega, ?_, hr'⟩
    intro he
    simpa [ha] using (mem_filter.mp he).2.2

/-- Every retained position passed its own color test. -/
theorem mem_keep (hp : p ∈ keep A {0} {N-1} fr fb) :
    p ∈ A ∧ (p ∈ redTests A N \ fr ∨ p ∈ blueTests A N fr \ fb) := by
  obtain ⟨hc, hb⟩ := mem_sdiff.mp hp
  obtain ⟨ht, hr⟩ := mem_sdiff.mp hc
  obtain ⟨ha, hl, _, he, _⟩ := mem_filter.mp ht
  refine ⟨ha, ?_⟩
  by_cases hv : p%2 = 0
  · exact .inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha, hv, hl, he⟩,
      fun h => hr (mem_biUnion.mpr ⟨p, h, mem_Ico.mpr (by omega)⟩)⟩)
  · exact .inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hc, by omega⟩,
      fun h => hb (mem_biUnion.mpr ⟨p, h, mem_Ico.mpr (by omega)⟩)⟩)

end DSA.Hardness.Trimming
