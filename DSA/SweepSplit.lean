/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSigns
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-way splitting with a common proportion

For a target fraction up to one half, round twice that fraction first
and halve the selected subset by signing its intervals. For a larger
fraction do the same for the complement. Every halving contracts the
old error by a factor of two and adds at most one half.
-/

namespace DSA.Sweep

open Finset

variable {ι : Type} (X : Instance ι)

/-- Active count, viewed as a rational to compare with fractional targets. -/
def count (I : Finset ι) (t : ℚ) : ℚ := ∑ i ∈ I, if X.Active i t then 1 else 0

theorem count_nonneg (I : Finset ι) (t : ℚ) : 0 ≤ count X I t :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem count_le (I : Finset ι) (t : ℚ) : count X I t ≤ (I.card : ℚ) := by
  unfold count
  simpa using sum_le_card_nsmul I (fun i => (if X.Active i t then (1:ℚ) else 0)) 1
    (fun _ _ => by split <;> norm_num)

variable [DecidableEq ι]

theorem count_sdiff {I J : Finset ι} (h : J ⊆ I) (t : ℚ) :
    count X (I \ J) t = count X I t - count X J t := sum_sdiff_eq_sub h

theorem half (I : Finset ι) :
    ∃ J ⊆ I, ∀ t, |2*count X J t - count X I t| ≤ 1 := by
  obtain ⟨s, hs, hd⟩ := Signs.interval_signs X I
  refine ⟨I.filter fun i => s i = 1, filter_subset _ _, fun t => ?_⟩
  have he : 2*count X (I.filter fun i => s i = 1) t - count X I t =
      ((∑ i ∈ I, if X.Active i t then s i else 0 : ℤ) : ℚ) := by
    rw [count, count, sum_filter, mul_sum, ← sum_sub_distrib, Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    rcases hs i hi with h | h <;> by_cases ht : X.Active i t <;> norm_num [h, ht]
  rw [he]
  exact_mod_cast hd t

omit [DecidableEq ι] in
private theorem halve_error {T A B z E : ℚ} (ha : |A - 2*z*T| ≤ E) (hb : |2*B - A| ≤ 1) :
    |B - z*T| ≤ (E+1)/2 := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem split_precision (I : Finset ι) {z : ℚ} (hz : 0 ≤ z) (hu : z ≤ 1) (b : ℕ) :
    ∃ J ⊆ I, ∀ t, |count X J t - z * count X I t| ≤ 1 + I.card / (2:ℚ)^b := by
  induction b generalizing z with
  | zero =>
    refine ⟨∅, empty_subset _, fun t => ?_⟩
    have hc := count_nonneg X I t
    have hm := (mul_le_of_le_one_left hc hu).trans (count_le X I t)
    have hl := mul_nonneg hz hc
    rw [show count X ∅ t = 0 by simp [count], abs_le, pow_zero, div_one]
    constructor <;> linarith
  | succ b ih =>
    have step (w : ℚ) (hw : 0 ≤ w) (hw' : 2*w ≤ 1) :
        ∃ B ⊆ I, ∀ t, |count X B t - w * count X I t| ≤ 1 + I.card / (2:ℚ)^(b+1) := by
      obtain ⟨A, hA, ha⟩ := ih (by linarith : 0 ≤ 2*w) hw'
      obtain ⟨B, hB, hb⟩ := half X A
      refine ⟨B, hB.trans hA, fun t => ?_⟩
      have hh := halve_error (ha t) (hb t)
      rw [pow_succ, ← div_div]
      linarith
    by_cases h : 2*z ≤ 1
    · exact step z hz h
    obtain ⟨B, hB, hb⟩ := step (1-z) (by linarith) (by linarith)
    refine ⟨I \ B, sdiff_subset, fun t => ?_⟩
    rw [count_sdiff X hB]
    have he := hb t
    rw [abs_le] at he ⊢
    constructor <;> linarith

/-- Two destinations, valid simultaneously at all slots. -/
theorem split_two (I : Finset ι) {z : ℚ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    ∃ J ⊆ I, (∀ t, |count X J t - z * count X I t| ≤ 2) ∧
      (∀ t, |count X (I \ J) t - (1-z)*count X I t| ≤ 2) := by
  obtain ⟨J, hJ, hj⟩ := split_precision X I hz hu I.card
  have hc : (I.card : ℚ) / 2^I.card ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (Nat.lt_two_pow_self (n := I.card)).le
  have hb (t : ℚ) : |count X J t - z * count X I t| ≤ 2 :=
    (hj t).trans (by linarith)
  refine ⟨J, hJ, hb, fun t => ?_⟩
  rw [count_sdiff X hJ]
  have he := hb t
  rw [abs_le] at he ⊢
  constructor <;> linarith

end DSA.Sweep
