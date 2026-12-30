/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadTime

@[expose] public section

/-!
# Continuing requests in the timed head construction

Every earlier iteration leaves two permanent children. Each later
iteration still has its waiting request. An earlier pair and a later
waiting request have the same total height, independently of the scale.
-/

namespace DSA.Hardness.Head.Timed

open Finset
open Spacing.Division (Kind)
open Spacing.Division.Kind

variable {h : ℕ}

theorem current_not_mem (i : Fin h) : current i ∉ fixed i := by
  unfold current
  split <;> simp [fixed, job, due, root]

theorem due_not_mem (i : Fin h) : due i ∉ fixed i := by
  simp [fixed, job, due]

theorem job_not_mem (i : Fin h) (k : Kind) : job i k ∉ fixed i := by
  simp [fixed, job, due]

theorem current_ne (i : Fin h) : current i ≠ due i := by
  unfold current
  split <;> simp [job, due, root]

private theorem due_sum (s : Finset (Fin h)) :
    ∑ j ∈ s.image due, units j = s.card * 14 := by
  have inj : Function.Injective (due (h := h)) := fun i j e => by simpa [due] using e
  rw [sum_image inj.injOn]
  simp [due, units]

private theorem job_sum (s : Finset (Fin h)) (k : Kind) :
    ∑ j ∈ s.image (fun i => job i k), units j = s.card * Spacing.Division.size k := by
  have inj : Function.Injective (fun i : Fin h => job i k) := fun i j e => by
    simpa [job] using e
  rw [sum_image inj.injOn]
  simp [job, units]

private theorem fixed_units (i : Fin h) : 21 + ∑ j ∈ fixed i, units j = (2*h+1)*7 := by
  have hd : Disjoint ((Iio i).image (fun j => job j first))
      ((Iio i).image (fun j => job j last)) := by
    refine disjoint_left.mpr ?_
    intro z hz hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    simp [job] at hy
  have hw : Disjoint ((Iio i).image (fun j => job j first) ∪
      (Iio i).image (fun j => job j last)) ((Ioi i).image due) := by
    refine disjoint_left.mpr ?_
    intro z hz hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    simp [job, due] at hz
  rw [fixed, sum_union hw, sum_union hd, due_sum, job_sum, job_sum,
      Fin.card_Iio, Fin.card_Ioi]
  simp only [Spacing.Division.size]
  omega

/-- The two departures account for 21 scaled units of the peak. -/
theorem fixed_load (i : Fin h) (a : ℕ) :
    3*(7*a) + ∑ j ∈ fixed i, height a j = peak h a := by
  rw [← Nat.mul_assoc, show (3:ℕ)*7 = 21 by decide]
  simpa only [add_mul, mul_assoc, sum_mul, height, peak] using
    congrArg (fun n => n * a) (fixed_units i)

theorem initial_load (h a : ℕ) :
    (∑ j ∈ Insert.insert (root (h := h)) (univ.image due), height a j) = peak h a := by
  have hr : root (h := h) ∉ univ.image due := by simp [root, due]
  have hu : ∑ j ∈ Insert.insert (root (h := h)) (univ.image due), units j = (2*h+1)*7 := by
    rw [sum_insert hr, due_sum, card_univ, Fintype.card_fin]
    simp only [root, units]
    omega
  simpa only [mul_assoc, sum_mul, height, peak] using congrArg (fun n => n * a) hu

end DSA.Hardness.Head.Timed
