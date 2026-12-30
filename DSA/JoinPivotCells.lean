/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPivot

@[expose] public section

/-!
# Greedy passes on the two sides

A palette associates row numbers to positions, and for each
outside request gives a set of usable row numbers. It is enough
that this set contain at least as many rows as the current
outside load requires. The two sides can use different grids.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] (X : Instance ι) (t : ℚ)

def Clear (X : Instance ι) (y : ι → ℚ) (i j : ι) :=
  y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i

structure Stack (X : Instance ι) (t H : ℚ) (y : ι → ℚ) : Prop where
  nonneg : 0 ≤ H
  bottom : ∀ i ∈ X.live t, 0 ≤ y i
  top : ∀ i ∈ X.live t, y i + X.height i ≤ H
  sep : ∀ i ∈ X.live t, ∀ j ∈ X.live t, i ≠ j → Clear X y i j

structure Extension (X : Instance ι) (t H : ℚ) (y : ι → ℚ) (r : Bool)
    (z : ι → ℚ) : Prop where
  bottom : ∀ i ∈ side X t r, 0 ≤ z i
  top : ∀ i ∈ side X t r, z i + X.height i ≤ H
  sep : ∀ i ∈ side X t r, ∀ j ∈ side X t r, i ≠ j → X.Meet i j → Clear X z i j
  avoid : ∀ i ∈ side X t r, ∀ j ∈ X.live t, X.Meet i j →
    z i + X.height i ≤ y j ∨ y j + X.height j ≤ z i

structure Palette (X : Instance ι) (t H : ℚ) (y : ι → ℚ) (r : Bool) where
  base : ℕ → ℚ
  free : ι → Finset ℕ
  enough : ∀ i ∈ side X t r,
    (present X (side X t r) (sample X r i)).card ≤ (free i).card
  bottom : ∀ i ∈ side X t r, ∀ k ∈ free i, 0 ≤ base k
  top : ∀ i ∈ side X t r, ∀ k ∈ free i, base k + X.height i ≤ H
  sep : ∀ i ∈ side X t r, ∀ k ∈ free i, ∀ j ∈ side X t r, ∀ l ∈ free j, k ≠ l →
    base k + X.height i ≤ base l ∨ base l + X.height j ≤ base k
  avoid : ∀ i ∈ side X t r, ∀ k ∈ free i, ∀ j ∈ X.live t, X.Meet i j →
    base k + X.height i ≤ y j ∨ y j + X.height j ≤ base k

variable {X t} {r : Bool} {H : ℚ} {y z u : ι → ℚ}

theorem Palette.color (A : Palette X t H y r) (s : Finset ι) (hs : s ⊆ side X t r) :
    ∃ c : ι → ℕ, (∀ i ∈ s, c i ∈ A.free i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → c i ≠ c j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi,last⟩ := exists_max_image s (priority X r) h
      obtain ⟨c,hc,hn⟩ := ih (s.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hs)
      let busy := present X (s.erase i) (sample X r i)
      have hh : busy ⊂ present X (side X t r) (sample X r i) := by
        apply (ssubset_iff_of_subset (filter_subset_filter _ ((erase_subset i s).trans hs))).mpr
        exact ⟨i,mem_filter.mpr ⟨hs hi,seen _ _ _⟩,fun h => notMem_erase i s (mem_filter.mp h).1⟩
      have hl : (busy.image c).card < (A.free i).card :=
        card_image_le.trans_lt ((card_lt_card hh).trans_le (A.enough _ (hs hi)))
      obtain ⟨k,hk,hf⟩ := exists_mem_notMem_of_card_lt_card hl
      have avail (j) (hj : j ∈ s) (hji : j ≠ i) (hm : X.Meet i j) : c j ≠ k := by
        have hb : j ∈ busy := mem_filter.mpr ⟨mem_erase.mpr ⟨hji,hj⟩,earlier hm (last j hj)⟩
        exact fun e => hf (mem_image.mpr ⟨j,hb,e⟩)
      refine ⟨fun j => if j = i then k else c j,?_,?_⟩
      · intro j hj
        by_cases he : j = i
        · subst j; simpa
        · simpa [he] using hc j (mem_erase.mpr ⟨he,hj⟩)
      · intro a ha b hb hab hm
        by_cases hai : a = i
        · subst a
          simpa [hab.symm] using (avail b hb hab.symm hm).symm
        by_cases hbi : b = i
        · subst b
          simpa [hai] using avail a ha hai (X.meet_symm hm)
        simpa [hai,hbi] using hn a (mem_erase.mpr ⟨hai,ha⟩) b (mem_erase.mpr ⟨hbi,hb⟩) hab hm
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem Palette.extend (A : Palette X t H y r) : ∃ z, Extension X t H y r z := by
  obtain ⟨c,hc,hn⟩ := A.color (side X t r) (Subset.refl _)
  exact ⟨fun i => A.base (c i),fun i hi => A.bottom i hi _ (hc i hi),
    fun i hi => A.top i hi _ (hc i hi),
    fun i hi j hj he hm => A.sep i hi _ (hc i hi) j hj _ (hc j hj) (hn i hi j hj he hm),
    fun i hi => A.avoid i hi _ (hc i hi)⟩

theorem combine_fit (hy : Stack X t H y) (hz : Extension X t H y false z)
    (hu : Extension X t H y true u) : X.Fits (fun i => ((if i ∈ X.live t then y i else
      if i ∈ side X t false then z i else u i : ℚ):ℝ)) H := by
  let v (i) := if i ∈ X.live t then y i else if i ∈ side X t false then z i else u i
  have hc (i) (hi : i ∈ X.live t) : v i = y i := by simp only [v,ite_eq_left hi]
  have hl (i) (hi : i ∈ side X t false) : v i = z i := by simp only [v,ite_eq_right (outside hi),ite_eq_left hi]
  have hr (i) (hi : i ∈ side X t true) : v i = u i := by
    have hn : i ∉ side X t false := fun h => opposite h hi ⟨X.valid _,X.valid _⟩
    simp only [v,ite_eq_right (outside hi),ite_eq_right hn]
  have hb (i) : 0 ≤ v i ∧ v i + X.height i ≤ H := by
    rcases split X t i with hi|hi|hi
    · rw [hc _ hi]; exact ⟨hy.bottom _ hi,hy.top _ hi⟩
    · rw [hl _ hi]; exact ⟨hz.bottom _ hi,hz.top _ hi⟩
    · rw [hr _ hi]; exact ⟨hu.bottom _ hi,hu.top _ hi⟩
  have hs (i j) (hn : i ≠ j) (hm : X.Meet i j) : Clear X v i j := by
    unfold Clear
    rcases split X t i with hi|hi|hi <;> rcases split X t j with hj|hj|hj
    · rw [hc _ hi,hc _ hj]; exact hy.sep _ hi _ hj hn
    · rw [hc _ hi,hl _ hj]; exact (hz.avoid _ hj _ hi (X.meet_symm hm)).symm
    · rw [hc _ hi,hr _ hj]; exact (hu.avoid _ hj _ hi (X.meet_symm hm)).symm
    · rw [hl _ hi,hc _ hj]; exact hz.avoid _ hi _ hj hm
    · rw [hl _ hi,hl _ hj]; exact hz.sep _ hi _ hj hn hm
    · exact False.elim (opposite hi hj hm)
    · rw [hr _ hi,hc _ hj]; exact hu.avoid _ hi _ hj hm
    · exact False.elim (opposite hj hi (X.meet_symm hm))
    · rw [hr _ hi,hr _ hj]; exact hu.sep _ hi _ hj hn hm
  refine ⟨Rat.cast_nonneg.mpr hy.nonneg,fun i => Rat.cast_nonneg.mpr (hb i).1,
    fun i => ?_,fun i j he hm => ?_⟩
  · exact_mod_cast (hb i).2
  · exact_mod_cast (show v i + X.height i ≤ v j ∨ v j + X.height j ≤ v i from hs i j he hm)

theorem combine (hy : Stack X t H y) (hz : Extension X t H y false z)
    (hu : Extension X t H y true u) : X.Feasible H := by
  exact ⟨_,combine_fit hy hz hu⟩

end DSA.Join.Pivot
