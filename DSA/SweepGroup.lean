/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSplit
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Common proportions

Split a set of destinations at a smallest-cardinality subset carrying
at least one third of the total mass. Every nonsingleton child has
relative mass at most two thirds. This contracts an inherited error of
six to four, leaving two for the next rounding.
-/
namespace DSA.Sweep

open Finset

variable {ι δ : Type} [DecidableEq δ] (w : δ → ℚ)

theorem weight_parts {U : Finset δ} (hp : ∀ i ∈ U, 0 < w i) (hu : 1 < U.card) :
    ∃ A ⊂ U, A.Nonempty ∧
      (A.card = 1 ∨ 3*(∑ i ∈ A, w i) ≤ 2*(∑ i ∈ U, w i)) ∧
      3*(∑ i ∈ U \ A, w i) ≤ 2*(∑ i ∈ U, w i) := by
  let W := ∑ i ∈ U, w i
  have hw : 0 < W := sum_pos hp (card_pos.mp (by omega))
  let C := U.powerset.filter fun A => W ≤ 3*(∑ i ∈ A, w i)
  have hc : U ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), by change W ≤ 3*W; linarith⟩
  obtain ⟨A, ha, hmin⟩ := exists_min_image C Finset.card ⟨U, hc⟩
  obtain ⟨hsub, hmass⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp hsub
  have hn : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hmass
    linarith
  have hleft : A.card = 1 ∨ 3*(∑ i ∈ A, w i) ≤ 2*W := by
    by_cases h : A.card = 1
    · exact Or.inl h
    right
    obtain ⟨a, ha⟩ := hn
    have low (B : Finset δ) (hb : B ⊆ U) (hlt : B.card < A.card) :
        3*(∑ i ∈ B, w i) < W := by
      by_contra! hhigh
      exact hlt.not_ge (hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb, hhigh⟩))
    have he := low (A.erase a) ((erase_subset _ _).trans hs) (card_erase_lt_of_mem ha)
    have hsingle := low {a} (singleton_subset_iff.mpr (hs ha))
      (by rw [card_singleton]; have := card_pos.mpr (show A.Nonempty from ⟨_, ha⟩); omega)
    rw [sum_singleton] at hsingle
    linarith [sum_erase_add A w ha]
  have hne : A ≠ U := by
    intro he
    rw [he] at hleft
    rcases hleft with h | h
    · omega
    · change 3*W ≤ 2*W at h
      linarith
  refine ⟨A, Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩, hn, hleft, ?_⟩
  rw [sum_sdiff_eq_sub hs]
  change 3*(W - ∑ i ∈ A, w i) ≤ 2*W
  linarith

private theorem child_error {A W n N y : ℚ} (hW : 0 < W) (ha : 0 ≤ A) (hl : A ≤ W)
    (parent : |n-W*N| ≤ 6) (rounded : |y-(A/W)*n| ≤ 2) :
    |y-A*N| ≤ 8 ∧ (3*A ≤ 2*W → |y-A*N| ≤ 6) := by
  have hn := div_nonneg ha hW.le
  have h1 := div_le_one_of_le₀ hl hW.le
  have ht : |y-A*N| ≤ 2 + A/W * 6 := by
    calc
      _ = |y-(A/W)*n + (A/W)*(n-W*N)| := by
        congr 1
        rw [mul_sub, ← mul_assoc _ W, div_mul_cancel₀ _ hW.ne']
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add rounded (by
        rw [abs_mul, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left parent hn))
  refine ⟨by linarith, fun h => ?_⟩
  have : A / W ≤ 2/3 := (div_le_iff₀ hW).mpr (by linarith)
  linarith

variable [DecidableEq ι] (X : Instance ι)

/-- Error against the final target, measured before the current split. -/
def Accurate (N : ℚ → ℚ) (U : Finset δ) (I : Finset ι) : Prop :=
  ∀ t, |count X I t - (∑ i ∈ U, w i)*N t| ≤ 8 ∧
    (1 < U.card → |count X I t - (∑ i ∈ U, w i)*N t| ≤ 6)

omit [DecidableEq δ] [DecidableEq ι] in
private theorem child_accurate {N : ℚ → ℚ} {U A : Finset δ} {I J : Finset ι}
    (hu : 1 < U.card) (hp : ∀ i ∈ U, 0 < w i) (hs : A ⊆ U)
    (hl : A.card = 1 ∨ 3*(∑ i ∈ A, w i) ≤ 2*(∑ i ∈ U, w i))
    (h : Accurate w X N U I)
    (hr : ∀ t, |count X J t - ((∑ i ∈ A, w i)/(∑ i ∈ U, w i))*count X I t| ≤ 2) :
    Accurate w X N A J := by
  intro t
  have hw := sum_pos hp (card_pos.mp (by omega))
  have ha := sum_nonneg (s := A) (f := w) fun i hi => (hp i (hs hi)).le
  have he := sum_le_sum_of_subset_of_nonneg hs (f := w) (fun i hi _ => (hp i hi).le)
  have hc := child_error hw ha he ((h t).2 hu) (hr t)
  exact ⟨hc.1, fun hcard => hc.2 (hl.resolve_left (by omega))⟩

private theorem assign_group (N : ℚ → ℚ) (U : Finset δ) (I : Finset ι)
    (hn : U.Nonempty) (hp : ∀ i ∈ U, 0 < w i) (h : Accurate w X N U I) :
    ∃ f : ι → δ, (∀ i ∈ I, f i ∈ U) ∧
      ∀ j ∈ U, ∀ t, |count X (I.filter fun i => f i = j) t - w j * N t| ≤ 8 := by
  induction U using Finset.strongInductionOn generalizing I with
  | _ U ih =>
    by_cases h1 : U.card = 1
    · obtain ⟨u, rfl⟩ := card_eq_one.mp h1
      refine ⟨fun _ => u, by simp, ?_⟩
      intro j hj t
      obtain rfl := mem_singleton.mp hj
      simpa using (h t).1
    have hu : 1 < U.card := by have := card_pos.mpr hn; omega
    obtain ⟨A, hA, ha, hleft, hright⟩ := weight_parts w hp hu
    have hb : (U \ A).Nonempty := Finset.sdiff_nonempty.mpr hA.2
    have hw := sum_pos hp hn
    have hwa := sum_pos (s := A) (f := w) (fun i hi => hp i (hA.1 hi)) ha
    have hle := sum_le_sum_of_subset_of_nonneg hA.1 (f := w) (fun i hi _ => (hp i hi).le)
    obtain ⟨J, hJ, hja, hjb⟩ := split_two X I (div_nonneg hwa.le hw.le)
      (div_le_one_of_le₀ hle hw.le)
    have hca := child_accurate w X hu hp hA.1 hleft h hja
    have hcb : Accurate w X N (U \ A) (I \ J) := by
      apply child_accurate w X hu hp sdiff_subset (Or.inr hright) h
      rw [sum_sdiff_eq_sub hA.1, sub_div, div_self hw.ne']
      exact hjb
    obtain ⟨f, hf, hfa⟩ := ih A hA J ha (fun i hi => hp i (hA.1 hi)) hca
    obtain ⟨g, hg, hgb⟩ := ih (U \ A) (sdiff_ssubset hA.1 ha) (I \ J) hb
      (fun i hi => hp i (mem_sdiff.mp hi).1) hcb
    let r := fun i => if i ∈ J then f i else g i
    refine ⟨r, ?_, ?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simpa [r, hj] using hA.1 (hf i hj)
      · simpa [r, hj] using (mem_sdiff.mp (hg i (mem_sdiff.mpr ⟨hi, hj⟩))).1
    · intro j hj t
      by_cases hja' : j ∈ A
      · have he : (I.filter fun i => r i = j) = J.filter fun i => f i = j := by
          ext i
          by_cases hi : i ∈ J
          · simp [r, hi, hJ hi]
          by_cases hil : i ∈ I
          · have hg' := (mem_sdiff.mp (hg i (mem_sdiff.mpr ⟨hil, hi⟩))).2
            have hne : g i ≠ j := fun e => hg' (e.symm ▸ hja')
            simp [r, hi, hne]
          · simp [hil, hi]
        rw [he]
        exact hfa _ hja' t
      · have he : (I.filter fun i => r i = j) = (I \ J).filter fun i => g i = j := by
          ext i
          by_cases hi : i ∈ J
          · have hne : f i ≠ j := fun e => hja' (e ▸ hf _ hi)
            simp [r, hi, hne]
          · simp [r, hi]
        rw [he]
        exact hgb _ (mem_sdiff.mpr ⟨hj, hja'⟩) t

/-- Common proportions lemma. Only positive destinations are used. -/
theorem common_proportions [Fintype δ] (I : Finset ι) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) :
    ∃ f : ι → δ, (∀ i ∈ I, 0 < w (f i)) ∧
      ∀ j t, |count X (I.filter fun i => f i = j) t - w j * count X I t| ≤ 8 := by
  let U := univ.filter fun j => 0 < w j
  have hu : ∑ j ∈ U, w j = 1 :=
    (sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (hw i) (Ne.symm h))).trans hs
  have hn : U.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hu
  have hp (i : δ) (hi : i ∈ U) : 0 < w i := (mem_filter.mp hi).2
  have acc : Accurate w X (count X I) U I := by
    intro t
    rw [hu]
    norm_num
  obtain ⟨f, hf, he⟩ := assign_group w X (count X I) U I hn hp acc
  refine ⟨f, fun i hi => hp _ (hf i hi), fun j t => ?_⟩
  by_cases hj : 0 < w j
  · exact he j (mem_filter.mpr ⟨mem_univ _, hj⟩) t
  have hwj := le_antisymm (not_lt.mp hj) (hw j)
  have hempty : (I.filter fun i => f i = j) = ∅ := by
    ext i
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨hi, rfl⟩
    exact hj (hp _ (hf i hi))
  rw [hempty, hwj]
  norm_num [count]

end DSA.Sweep
