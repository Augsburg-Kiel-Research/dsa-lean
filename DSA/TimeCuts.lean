/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeMarks
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Children cut by endpoint variation

Use the quotient of cumulative endpoint weight, counting both starts
and stops. Counting from the beginning of the entire unit instead of
the gap is harmless because only differences enter the estimates.
-/
namespace DSA.Time
open Finset
variable {ι : Type} (X : Instance ι)

def passed (B : Finset ι) (f : ι → ℚ) (t : ℚ) := B.filter fun i => f i ≤ t

def variation (B : Finset ι) (t : ℚ) :=
  width X (passed B X.start t) + width X (passed B X.stop t)

def part (B : Finset ι) (a t : ℚ) := ⌊variation X B t / a⌋₊

theorem variation_nonneg (B : Finset ι) (t : ℚ) : 0 ≤ variation X B t :=
  add_nonneg (width_nonneg X _) (width_nonneg X _)

theorem variation_le (B : Finset ι) (t : ℚ) : variation X B t ≤ 2 * width X B := by
  rw [two_mul]
  exact add_le_add (width_mono X (filter_subset _ _)) (width_mono X (filter_subset _ _))

theorem passed_mono (B : Finset ι) (f : ι → ℚ) {s t : ℚ} (hst : s ≤ t) :
    passed B f s ⊆ passed B f t := by
  intro i hi
  obtain ⟨hb,hl⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hb, hl.trans hst⟩

theorem part_mono (B : Finset ι) {a : ℚ} (ha : 0 < a) :
    Monotone (part X B a) := by
  intro s t hst
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (add_le_add (width_mono X (passed_mono _ _ hst))
      (width_mono X (passed_mono _ _ hst))) ha.le)

theorem part_count (B : Finset ι) {a : ℚ} (ha : 0 < a) (hb : width X B ≤ 1)
    (gap : Finset ℚ) : (gap.image (part X B a)).card ≤ ⌊2/a⌋₊ + 1 := by
  have hs : gap.image (part X B a) ⊆ range (⌊2/a⌋₊ + 1) := by
    apply image_subset_iff.mpr
    intro t _
    apply mem_range.mpr
    apply Nat.lt_succ_iff.mpr
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right ((variation_le X B t).trans (by linarith)) ha.le
  exact (card_le_card hs).trans (card_range _).le

theorem same_part (B : Finset ι) {a s t : ℚ} (ha : 0 < a)
    (he : part X B a s = part X B a t) : variation X B t < variation X B s + a := by
  have hl := Nat.floor_le (div_nonneg (variation_nonneg X B s) ha.le)
  unfold part at he
  rw [he] at hl
  have h := (Nat.lt_floor_add_one (variation X B t / a)).trans_le
    (add_le_add_left hl 1)
  rw [div_lt_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h
  exact h

theorem passed_add [DecidableEq ι] (B : Finset ι) (f : ι → ℚ) {s t : ℚ} (hst : s ≤ t) :
    width X (passed B f t \ passed B f s) + width X (passed B f s) = width X (passed B f t) :=
  sum_sdiff (passed_mono B f hst)

/-- Every long request which is only partially present in the child
contributes at least one endpoint inside it. -/
theorem partial_width (B C : Finset ι) (hC : C ⊆ B) {a : ℚ} (ha : 0 < a)
    {V : Finset ℚ} (same : ∀ s ∈ V, ∀ t ∈ V, part X B a s = part X B a t)
    (touch : ∀ i ∈ C, ∃ t ∈ V, X.Active i t)
    (miss : ∀ i ∈ C, ∃ t ∈ V, ¬X.Active i t) :
    width X C ≤ a := by
  classical
  by_cases hv : V.Nonempty
  · let s := V.min' hv
    let t := V.max' hv
    have le : s ≤ t := min'_le V _ (max'_mem V hv)
    have hst := same_part X B ha (same s (min'_mem _ _) t (max'_mem _ _))
    let diff := fun f => passed B f t \ passed B f s
    have hs : C ⊆ diff X.start ∪ diff X.stop := by
      intro i hi
      obtain ⟨u,hu,hu₁,hu₂⟩ := touch i hi
      obtain ⟨v,hv,hm⟩ := miss i hi
      have sv : s ≤ v := min'_le _ _ hv
      have su : s ≤ u := min'_le _ _ hu
      have vt : v ≤ t := le_max' _ _ hv
      have ut : u ≤ t := le_max' _ _ hu
      by_cases hl : X.start i ≤ v
      · have he : X.stop i ≤ v := le_of_not_gt fun h => hm ⟨hl, h⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hC hi, he.trans vt⟩,
          fun h => (su.trans_lt hu₂).not_ge (mem_filter.mp h).2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hC hi, hu₁.trans ut⟩,
          fun h => hl ((mem_filter.mp h).2.trans sv)⟩)
    apply (width_mono X hs).trans
    apply (width_union X _ _).trans
    unfold diff
    unfold variation at hst
    linarith [passed_add X B X.start le, passed_add X B X.stop le]
  · have hc : C = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨u,hu,_⟩ := touch i hi
      exact hv ⟨u,hu⟩
    simpa [hc,width] using ha.le

end DSA.Time
