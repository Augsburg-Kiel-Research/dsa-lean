/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRanks
public import DSA.Bounds

@[expose] public section

/-!
# The branch with no outside requests

The maximum outside height includes zero in its defining finite set. This
covers the empty instance and permits stacking before any division by the
outside height or the peak.
-/

namespace DSA.Box

open Finset

variable {ι : Type} [Fintype ι] (X : Instance ι) (t : ℚ)

def outsideHeight : ℚ :=
  (insert 0 ((univ.filter fun i => ¬ X.Active i t).image X.height)).max'
    (insert_nonempty _ _)

theorem outsideHeight_nonneg : 0 ≤ outsideHeight X t := le_max' _ _ (mem_insert_self _ _)

theorem height_le_outside {i : ι} (hi : ¬ X.Active i t) : X.height i ≤ outsideHeight X t :=
  by
    apply le_max'
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem outsideHeight_le_peak : outsideHeight X t ≤ X.peak := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact X.peak_nonneg
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact X.height_le_peak i

theorem outsideHeight_zero : outsideHeight X t = 0 ↔ ∀ i, X.Active i t := by
  constructor
  · intro h i
    by_contra hi
    exact (X.pos i).not_ge ((height_le_outside X t hi).trans_eq h)
  · intro h
    apply le_antisymm _ (outsideHeight_nonneg X t)
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · obtain ⟨i,hi,_⟩ := mem_image.mp hx
      exact False.elim ((mem_filter.mp hi).2 (h i))

/-- The rational stack is optimal even against arbitrary real bottoms. -/
theorem all_central (h : outsideHeight X t = 0) :
    ∃ y : ι → ℚ, X.Optimal (fun i => (y i : ℝ)) X.peak := by
  have hall := (outsideHeight_zero X t).mp h
  have he : X.live t = univ := by ext i; simp [hall i]
  have hw : (∑ i, X.height i) ≤ X.peak := by
    simpa [Instance.load,he] using X.load_le_peak t
  obtain ⟨r,hr⟩ := ranked X univ X.start
  refine ⟨r,⟨by exact_mod_cast X.peak_nonneg,?_,?_,?_⟩,?_⟩
  · intro i
    exact_mod_cast hr.low i (mem_univ i)
  · intro i
    exact_mod_cast (hr.high i (mem_univ i)).trans hw
  · intro i j hij _
    rcases hr.sep i (mem_univ i) j (mem_univ j) hij with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · rintro H ⟨y,hy⟩
    exact hy.peak_le

end DSA.Box
