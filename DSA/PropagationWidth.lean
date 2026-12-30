/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationDefs

@[expose] public section

/-!
# Sum of widths at bounded address depth

Split the calculation at endpoints. Between consecutive cuts each
interval contributes its indicator at the left endpoint times the
width. This uses exactly the half-open depth convention.
-/
namespace DSA.Project
open Finset
open scoped Classical

variable {F : Finset Seg} {L U : ℚ} {q : ℕ}

theorem left_endpoint {I : Seg} (h : I ∈ F) : I.1 ∈ endpoints F :=
  mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩)

theorem right_endpoint {I : Seg} (h : I ∈ F) : I.2 ∈ endpoints F :=
  mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)

def cumulative (I : Seg) (x : ℚ) := min I.2 (max x I.1)

theorem cumulative_sum (h : ∀ I ∈ F, I.1 < I.2) (hd : ∀ x, depth F x ≤ q) (hl : L ≤ U) :
    ∑ I ∈ F, (cumulative I U - cumulative I L) ≤ (q:ℚ)*(U-L) := by
  suffices hh : ∀ (T : Finset ℚ) (l u : ℚ), l ≤ u →
      (∀ x ∈ endpoints F, l < x → x < u → x ∈ T) →
      ∑ I ∈ F, (cumulative I u-cumulative I l) ≤ (q:ℚ)*(u-l) by
    exact hh (endpoints F) L U hl (fun _ hx _ _ => hx)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro l u hlu ht
    have he (I : Seg) (hi : I ∈ F) :
        cumulative I u - cumulative I l = if covers I l then u-l else 0 := by
      have ha := h I hi
      unfold cumulative
      split
      · rename_i hI
        have hu : u ≤ I.2 := le_of_not_gt fun h' =>
          notMem_empty _ (ht _ (right_endpoint hi) hI.2 h')
        rw [max_eq_left (hI.1.trans hlu),max_eq_left hI.1,min_eq_right hu,min_eq_right hI.2.le]
      · rename_i hn
        by_cases he : I.1 ≤ l
        · have hb : I.2 ≤ l := le_of_not_gt fun h' => hn ⟨he,h'⟩
          rw [max_eq_left (he.trans hlu),max_eq_left he,min_eq_left (hb.trans hlu),min_eq_left hb,sub_self]
        · have hb : u ≤ I.1 := le_of_not_gt fun h' =>
            notMem_empty _ (ht _ (left_endpoint hi) (not_le.mp he) h')
          rw [max_eq_right hb,max_eq_right (hlu.trans hb),sub_self]
    rw [sum_congr rfl he,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd _)) (sub_nonneg.mpr hlu)
  | @insert x T hx ih =>
    intro l u hlu ht
    by_cases hc : l < x ∧ x < u
    · have h₁ := ih l x hc.1.le fun z hz hl' hu' =>
        (mem_insert.mp (ht z hz hl' (hu'.trans hc.2))).resolve_left hu'.ne
      have h₂ := ih x u hc.2.le fun z hz hl' hu' =>
        (mem_insert.mp (ht z hz (hc.1.trans hl') hu')).resolve_left hl'.ne'
      have hs := add_le_add h₁ h₂
      rw [← sum_add_distrib,← mul_add] at hs
      simp only [sub_add_sub_cancel'] at hs
      exact hs
    · apply ih l u hlu
      intro z hz h₁ h₂
      exact (mem_insert.mp (ht z hz h₁ h₂)).resolve_left fun he =>
        hc (he ▸ And.intro h₁ h₂)

theorem Valid.sum_width (h : Valid F L U q) (hl : L ≤ U) :
    ∑ I ∈ F, width I ≤ (q:ℚ)*(U-L) := by
    have he (I : Seg) (hi : I ∈ F) : width I = cumulative I U-cumulative I L := by
      obtain ⟨ha,hb,hc⟩ := h.1 _ hi
      simp only [cumulative,width,max_eq_right ha,min_eq_right hb.le,
        min_eq_left (hc.trans (le_max_left U I.1))]
    exact (sum_congr rfl he).le.trans (cumulative_sum (fun i hi => (h.1 i hi).2.1) h.2 hl)

end DSA.Project
