/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationWidth

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! Address geometry. A portion of a job is measured by the
difference of its cumulative widths at the two cuts. Intersections
of width zero require no special cases. -/

variable {I J R : Seg} {x y : ℚ}

def Proper (I : Seg) := I.1 < I.2
def Contains (R I : Seg) := R.1 ≤ I.1 ∧ I.2 ≤ R.2
def Apart (I J : Seg) := I.2 ≤ J.1 ∨ J.2 ≤ I.1
def Overlap (I J : Seg) := I.1 < J.2 ∧ J.1 < I.2

def portion (I J : Seg) := cumulative I J.2 - cumulative I J.1

theorem Proper.width (h : Proper I) : 0 < width I := sub_pos.mpr h

theorem Contains.refl (I : Seg) : Contains I I := ⟨le_rfl,le_rfl⟩
theorem Contains.trans (h : Contains R I) (g : Contains I J) : Contains R J :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem Apart.symm (h : Apart I J) : Apart J I := Or.symm h
theorem Apart.sub (h : Apart I J) (g : Contains I R) : Apart R J :=
  h.imp (g.2.trans ·) (·.trans g.1)

theorem Apart.no (h : Apart I J) (g : Overlap I J) : False :=
  h.elim g.2.not_ge g.1.not_ge

theorem Apart.neq (h : Apart I J) (hi : Proper I) : I ≠ J := by
  rintro rfl
  exact h.no ⟨hi,hi⟩

theorem Overlap.symm (h : Overlap I J) : Overlap J I := ⟨h.2,h.1⟩
theorem Overlap.sub (h : Overlap I J) (g : Contains R I) : Overlap R J :=
  ⟨g.1.trans_lt h.1,h.2.trans_le g.2⟩

theorem not_apart (h : ¬ Apart I J) : Overlap I J :=
  ⟨lt_of_not_ge (fun e => h (.inr e)),lt_of_not_ge (fun e => h (.inl e))⟩

theorem covers_sub (h : covers I x) (g : Contains R I) : covers R x :=
  ⟨g.1.trans h.1,h.2.trans_le g.2⟩

theorem overlap_of_point (h : covers I x) (g : covers J x) : Overlap I J :=
  ⟨h.1.trans_lt g.2,g.1.trans_lt h.2⟩

theorem Overlap.contains (h : Overlap I J) (g : ¬ arc I J) : Contains I J :=
  ⟨le_of_not_gt fun e => g (.inl ⟨e,h.1⟩),le_of_not_gt fun e => g (.inr ⟨h.2,e⟩)⟩

theorem cumulative_mono (I : Seg) : Monotone (cumulative I) :=
  fun _ _ h => min_le_min le_rfl (max_le_max h le_rfl)

theorem portion_nonneg (I : Seg) (h : Proper J) : 0 ≤ portion I J :=
  sub_nonneg.mpr (cumulative_mono I (le_of_lt h))

theorem cumulative_low (hi : Proper I) (h : x ≤ I.1) : cumulative I x = I.1 := by
  rw [cumulative,max_eq_right h,min_eq_right (le_of_lt hi)]

theorem cumulative_high (h : I.2 ≤ x) : cumulative I x = I.2 :=
  min_eq_left (h.trans (le_max_left ..))

theorem Contains.portion_eq (h : Contains R I) (hi : Proper I) : portion I R = width I := by
  rw [portion,cumulative_low hi h.1,cumulative_high h.2,width]

theorem Contains.portion_all (h : Contains R I) (hi : Proper I) : portion R I = width I := by
  have hh : I.1 ≤ I.2 := le_of_lt hi
  rw [portion,cumulative,cumulative,max_eq_left h.1,max_eq_left (h.1.trans hh),
    min_eq_right h.2,min_eq_right (hh.trans h.2),width]

theorem Apart.empty (h : Apart I J) (hi : Proper I) (hj : Proper J) : portion I J = 0 := by
  rcases h with h | h
  · rw [portion,cumulative_high h,cumulative_high (h.trans (le_of_lt hj)),sub_self]
  rw [portion,cumulative_low hi h,cumulative_low hi ((le_of_lt hj).trans h),sub_self]

theorem portion_pos (h : 0 < portion I J) (hi : Proper I) (hj : Proper J) : Overlap I J :=
  not_apart fun g => h.ne' (g.empty hi hj)

theorem portion_le (I : Seg) (h : Contains R J) :
    portion I J ≤ portion I R :=
  sub_le_sub (cumulative_mono I h.2) (cumulative_mono I h.1)

end
end DSA.Project
