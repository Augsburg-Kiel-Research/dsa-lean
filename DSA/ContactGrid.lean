/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactStrip

@[expose] public section

/-!
# Geometry of the temporal test

Assign a small job to the cell containing the bottom of its dilated
envelope. The spare factor 1+a absorbs the last job in each cell.
This permits whole-job assignments even in the comparison.
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} (p : Params)

def cut (n : ℕ) := (n:ℝ)*p.W
def cell (x : ℝ) := ⌊x/(p.W:ℝ)⌋₊
def anchor (x : ℝ) := (1+(p.a:ℝ))*x

theorem positive : 0 < (p.W:ℝ) := Rat.cast_pos.mpr p.wp
theorem error : 0 < (p.a:ℝ) := Rat.cast_pos.mpr p.pos
theorem limit : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim

theorem left {x : ℝ} (hx : 0 ≤ x) : cut p (cell p x) ≤ x :=
  (le_div_iff₀ (positive p)).mp (Nat.floor_le (div_nonneg hx (positive p).le))

theorem right (x : ℝ) : x < cut p (cell p x)+p.W := by
  have hh := (div_lt_iff₀ (positive p)).mp (Nat.lt_floor_add_one (x/(p.W:ℝ)))
  rwa [add_mul,one_mul] at hh

theorem ordered {i j : ℕ} (h : i < j) : cut p i+p.W ≤ cut p j := by
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (positive p).le
  simpa [cut,Nat.cast_succ,add_mul] using hh

theorem apart (i j : ℕ) (h : i ≠ j) : Separate (cut p i) p.W (cut p j) p.W :=
  (lt_or_gt_of_ne h).imp (ordered p) (ordered p)

theorem index {x : ℝ} {i : ℕ} (h : cut p i ≤ x) (h' : x < cut p i+p.W) : cell p x = i := by
  have hx : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg _) (positive p).le).trans h
  by_contra hn
  rcases apart p _ _ hn with ha|hb
  · exact (not_lt.mpr (ha.trans h)) (right p x)
  · exact (not_lt.mpr (hb.trans (left p hx))) h'

theorem allowance : (1+(p.a:ℝ))*(p.u:ℝ) ≤ (p.a:ℝ)*p.W := by
  have hb : (1+p.a)*p.B ≤ p.W := by
    unfold Params.B
    rw [← mul_div_assoc,div_le_iff₀ (by have := p.queues; positivity)]
    have he : (1+p.a)*p.a ≤ 64*(p.Q:ℚ) := by nlinarith [p.pos,p.lim,p.Q1]
    linarith [mul_le_mul_of_nonneg_right he p.wp.le]
  have hh : (1+p.a)*p.u ≤ p.a*p.W := by
    rw [Params.u,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb p.pos.le
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

variable {X : Instance ι} {y : ι → ℝ} {H : ℝ}

theorem anchor_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ anchor p x :=
  mul_nonneg (by linarith [error p]) hx

theorem headroom (hy : X.Fits y H) (i : ι) :
    anchor p (y i) + (1+(p.a:ℝ))*X.height i ≤ anchor p H := by
  unfold anchor
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hy.top i) (by linarith [error p])

theorem order (hy : X.Fits y H) {i j : ι} (hn : i ≠ j) (hm : X.Meet i j) :
    Separate (anchor p (y i)) ((1+(p.a:ℝ))*X.height i)
      (anchor p (y j)) ((1+(p.a:ℝ))*X.height j) := by
  unfold Separate anchor
  rw [← mul_add,← mul_add]
  exact (hy.sep _ _ hn hm).imp
    (fun h => mul_le_mul_of_nonneg_left h (by linarith [error p]))
    (fun h => mul_le_mul_of_nonneg_left h (by linarith [error p]))

end
end DSA.Batch.Contact
