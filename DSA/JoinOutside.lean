/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutsideBoxes
public import DSA.JoinOutsideRatio
public import DSA.JoinLaminar

@[expose] public section

/-!
# Maximum height away from one slot

A pointwise common-height boxing of the outside requests, followed
by two greedy passes around the same slot, gives the exponent 3/11.
All central heights are unrestricted.
-/

namespace DSA.Join.Pivot
open Finset Box Box.Algorithm Box.Fine
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {t h : ℚ}

theorem outside_height (hh : 0 < h) (hl : h ≤ X.peak)
    (hs : ∀ i, ¬X.Active i t → X.height i ≤ h) :
    X.Feasible ((X.peak+10*excess X.peak h:ℚ):ℝ) ∧
    (10*excess X.peak h)^11 ≤
      (10^28)^11 * h^3 * (level X.peak h + 1)^12 * X.peak^8 := by
  refine ⟨?_,outside_order hh hl⟩
  let q := chooseOrder (level X.peak h)
  let A := excess X.peak h
  let B := height q h
  let v := Fine.pointwise X q h (rest X t).toList
  have hq : 2 ≤ q := order_ge_two _
  have hb : 0 < B := height_pos hq hh
  have hx : ∀ i ∈ (rest X t).toList, X.height i ≤ h := by
    intro i hi
    exact hs i (fun ha => (mem_sdiff.mp (mem_toList.mp hi)).2 (X.mem_live.mpr ha))
  have hg := pointwise_bound hq hh (nodup_toList _) hx
  let Y := joint X t v hb
  obtain ⟨ha,hb',hw⟩ := outside_width hh hl
  have hp : Y.peak ≤ X.peak+A := by
    rw [Instance.peak]
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact add_nonneg X.peak_nonneg ha.le
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (joint_load X t v hb (by simp; positivity) hg _).trans (excess_bound hh hl)
  have hc : Y.peak*B ≤ A^2 := (mul_le_mul_of_nonneg_right hp hb.le).trans hw
  have he : Y.peak+4*A+5*max B B ≤ X.peak+10*A := by
    rw [max_self]
    change B ≤ A at hb'
    linarith
  exact joint_restore X t v hb hg.good
    (one_slot_width hb hb ha hc (side_height X t v hb) (side_height X t v hb) he)

theorem no_outside (hs : ∀ i, X.Active i t) : X.Feasible X.peak := by
  apply laminar_alone (t := t)
  · intro i hi
    exact False.elim (outside hi (X.mem_live.mpr (hs i)))
  · exact eq_empty_of_forall_notMem (fun i hi => outside hi (X.mem_live.mpr (hs i)))

theorem maximum_outside (X : Instance ι) (t : ℚ) :
    (∀ i, X.Active i t) ∧ X.Feasible X.peak ∨
    ∃ i, ¬X.Active i t ∧ (∀ j, ¬X.Active j t → X.height j ≤ X.height i) ∧
      ∃ E : ℚ, 0 ≤ E ∧ X.Feasible ((X.peak+E:ℚ):ℝ) ∧
        E^11 ≤ (10^28)^11 * (X.height i)^3 * (level X.peak (X.height i)+1)^12 * X.peak^8 := by
  by_cases hs : ∀ i, X.Active i t
  · exact Or.inl ⟨hs,no_outside hs⟩
  push Not at hs
  obtain ⟨u,hu⟩ := hs
  have hn : (rest X t).Nonempty :=
    ⟨u,mem_sdiff.mpr ⟨mem_univ _,fun h => hu (X.mem_live.mp h)⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image _ X.height hn
  have hh (j) (hj : ¬X.Active j t) : X.height j ≤ X.height i :=
    hm j (mem_sdiff.mpr ⟨mem_univ _,fun h => hj (X.mem_live.mp h)⟩)
  have he := (outside_width (X.pos i) (X.height_le_peak i)).1
  exact Or.inr ⟨i,fun h => (mem_sdiff.mp hi).2 (X.mem_live.mpr h),hh,_,
    mul_nonneg (by norm_num : (0:ℚ) ≤ 10) he.le,
    outside_height (X.pos i) (X.height_le_peak i) hh⟩

end DSA.Join.Pivot
