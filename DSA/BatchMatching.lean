/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# Saturating the full columns

A fractional assignment has row sums one and column sums at most one.
We round on its support, while covering every tight column. To apply
Hall's theorem to a square matrix, reflect the original matrix across
the diagonal and fill the remaining diagonal entries with the slacks.
-/
namespace DSA.Batch
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem supported_permutation (w : ι → ι → ℝ)
    (hn : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j = 1) :
    ∃ f : ι → ι, Function.Bijective f ∧ ∀ i, 0 < w i (f i) := by
  classical
  let t (i : ι) := univ.filter fun j => 0 < w i j
  have hall (s : Finset ι) : s.card ≤ (s.biUnion t).card := by
    have rows (i : ι) (hi : i ∈ s) : ∑ j ∈ s.biUnion t, w i j = 1 := by
      rw [← hr i]
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact le_antisymm (le_of_not_gt fun h => hj
        (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)) (hn _ _)
    have cols (j : ι) : ∑ i ∈ s, w i j ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hn _ _)).trans_eq (hc j)
    have hv := sum_le_sum (s := s.biUnion t) fun j _ => cols j
    rw [sum_comm,sum_congr rfl rows] at hv
    simpa using hv
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩,
    fun i => (mem_filter.mp (h i)).2⟩

theorem assignment (w : ι → κ → ℝ) (hn : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j ≤ 1) :
    ∃ f : ι → κ, Function.Injective f ∧ (∀ i, 0 < w i (f i)) ∧
      ∀ j, ∑ i, w i j = 1 → ∃ i, f i = j := by
  classical
  let W : ι ⊕ κ → ι ⊕ κ → ℝ
    | .inl _, .inl _ => 0
    | .inl i, .inr j => w i j
    | .inr j, .inl i => w i j
    | .inr j, .inr k => if j = k then 1 - ∑ i, w i k else 0
  have hpos : ∀ i j, 0 ≤ W i j := by
    rintro (i|j) (k|l)
    · exact le_rfl
    · exact hn _ _
    · exact hn _ _
    · change 0 ≤ if j = l then 1 - ∑ i, w i l else 0
      split
      · exact sub_nonneg.mpr (hc _)
      · exact le_rfl
  have hrow : ∀ i, ∑ j, W i j = 1 := by
    rintro (i|j) <;> rw [Fintype.sum_sum_type] <;> simp [W,hr]
  have hcol : ∀ j, ∑ i, W i j = 1 := by
    rintro (i|j) <;> rw [Fintype.sum_sum_type] <;> simp [W,hr]
  obtain ⟨g,hg,h⟩ := supported_permutation W hpos hrow hcol
  have he (i : ι) : ∃ j, g (.inl i) = .inr j := by
    have hv := h (.inl i)
    cases e : g (.inl i) with
    | inl k => rw [e] at hv; exact (lt_irrefl _ hv).elim
    | inr j => exact ⟨j,rfl⟩
  choose f hf using he
  refine ⟨f,fun i j e => Sum.inl.inj (hg.1 (by rw [hf,hf,e])),?_,?_⟩
  · intro i
    have hv := h (.inl i)
    rw [hf] at hv
    exact hv
  · intro j hj
    obtain ⟨i,hi⟩ := hg.2 (.inr j)
    have hv := h i
    rw [hi] at hv
    cases i with
    | inl i => exact ⟨i,Sum.inr.inj ((hf i).symm.trans hi)⟩
    | inr k => simp [W,hj] at hv

end DSA.Batch
