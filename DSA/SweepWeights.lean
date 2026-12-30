/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepGroup
public import DSA.SweepDyadic
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Restoring arbitrary heights after rounding proportions

Round heights up temporarily in geometric classes. Round the assignment
within each class and restore the true heights. The sum of the class
representatives is bounded independently of the smallest input height.
-/
namespace DSA.Sweep

open Finset

variable {ι δ : Type} (X : Instance ι)

def demand (I : Finset ι) (x : ι → ℚ) (t : ℚ) : ℚ :=
  ∑ i ∈ I, if X.Active i t then x i else 0

def levelHeight (H z : ℚ) (n : ℕ) : ℚ := H / (1+z)^n

theorem level_exists {u H z : ℚ} (hu : 0 < u) (hh : u ≤ H) (hz : 0 < z) :
    ∃ n, u ≤ levelHeight H z n ∧ levelHeight H z n ≤ (1+z)*u := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (H/u) (show 1 < 1+z by linarith)
  have he : ∃ n, H < (1+z)^n * u := ⟨k, (div_lt_iff₀ hu).mp hk⟩
  have hp := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h, pow_zero, one_mul] at hp
    linarith
  | succ n =>
    have hl := le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))
    rw [h, pow_succ] at hp
    refine ⟨n, (le_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩
    · rwa [mul_comm]
    · linarith

theorem level_sum {H z : ℚ} (hh : 0 ≤ H) (hz : 0 < z) (S : Finset ℕ) :
    ∑ n ∈ S, levelHeight H z n ≤ H * (1+z) / z := by
  obtain ⟨k, hk⟩ := exists_nat_subset_range S
  refine le_trans (sum_le_sum_of_subset_of_nonneg hk (fun n _ _ => by
    unfold levelHeight; positivity)) ?_
  let g := fun n => levelHeight H z n * (1+z) / z
  have he (n : ℕ) : levelHeight H z n = g n - g (n+1) := by
    simp only [g, levelHeight, pow_succ]
    field_simp
    ring
  have h0 : g 0 = H * (1+z)/z := by simp [g, levelHeight]
  have hl : 0 ≤ g k := by unfold g levelHeight; positivity
  calc
    _ = ∑ n ∈ range k, (g n - g (n+1)) := sum_congr rfl fun n _ => he n
    _ = g 0 - g k := sum_range_sub' g k
    _ ≤ _ := by rw [h0]; exact sub_le_self _ hl

variable [DecidableEq δ]

/-- A bound for the assignment of any subfamily of a single class. -/
def Discrepancy (I : Finset ι) (w : ι → δ → ℚ) (E : ℚ) : Prop :=
  ∀ S ⊆ I, ∃ f : ι → δ, (∀ i ∈ S, 0 < w i (f i)) ∧ ∀ j t,
    demand X S (fun i => if f i = j then 1 else 0) t ≤ demand X S (fun i => w i j) t + E

theorem common_discrepancy [Fintype δ] [DecidableEq ι] (I : Finset ι) (w : δ → ℚ)
    (hn : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    Discrepancy X I (fun _ => w) 8 := by
  intro S _
  obtain ⟨f, hf, he⟩ := common_proportions w X S hn hs
  refine ⟨f, hf, ?_⟩
  intro j t
  have h := (abs_le.mp (he j t)).2
  have h1 : count X (S.filter fun i => f i = j) t =
      demand X S (fun i => if f i = j then 1 else 0) t := by
    rw [count, sum_filter, demand]
    exact sum_congr rfl fun i _ => by by_cases h : X.Active i t <;> simp [h]
  have h2 : w j * count X S t = demand X S (fun _ => w j) t := by
    rw [count, mul_sum, demand]
    exact sum_congr rfl fun i _ => by by_cases h : X.Active i t <;> simp [h]
  rw [h1, h2] at h
  linarith

theorem arbitrary_discrepancy [Fintype δ] [Nonempty δ] [DecidableEq ι]
    (I : Finset ι) (w : ι → δ → ℚ) (hn : ∀ i ∈ I, ∀ j, 0 ≤ w i j)
    (hs : ∀ i ∈ I, ∑ j, w i j = 1) :
    Discrepancy X I w (1 + Fintype.card δ) := by
  classical
  intro S hS
  let Y : Instance S := ⟨fun i => X.start i, fun i => X.stop i, fun i => X.height i,
    fun i => X.valid i, fun i => X.pos i⟩
  obtain ⟨f, hf, he⟩ := Pairs.round_fractions Y (fun i => w i)
    (fun i => hn i (hS i.property)) (fun i => hs i (hS i.property))
  let g := fun i => if hi : i ∈ S then f ⟨i, hi⟩ else Classical.arbitrary δ
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    simpa [g, hi] using hf ⟨i, hi⟩
  · intro j t
    have hm (r : ι → ℚ) : demand X S r t = ∑ i ∈ Y.live t, r i := by
      rw [demand, ← sum_attach S, attach_eq_univ, Instance.live, sum_filter]
      rfl
    rw [hm, hm]
    have h := (abs_le.mp (he j t)).2
    have hg (i : S) : g i = f i := by simp [g, i.property]
    simp_rw [hg]
    linarith

private theorem single_weighted {S : Finset ι} {w : ι → δ → ℚ} {E m z : ℚ}
    (hm : 0 ≤ m) (hclass : ∀ i ∈ S, X.height i ≤ m ∧ m ≤ (1+z)*X.height i)
    (wn : ∀ i ∈ S, ∀ j, 0 ≤ w i j) {f : ι → δ}
    (he : ∀ j t, demand X S (fun i => if f i = j then 1 else 0) t ≤
      demand X S (fun i => w i j) t + E) (j : δ) (t : ℚ) :
    demand X S (fun i => if f i = j then X.height i else 0) t ≤
      (1+z) * demand X S (fun i => X.height i * w i j) t + E*m := by
  calc
    _ ≤ m * demand X S (fun i => if f i = j then 1 else 0) t := by
      rw [demand, demand, mul_sum]
      apply sum_le_sum
      intro i hi
      by_cases ht : X.Active i t <;> by_cases hj : f i = j <;> simp [ht, hj, (hclass i hi).1]
    _ ≤ m * (demand X S (fun i => w i j) t + E) := mul_le_mul_of_nonneg_left (he j t) hm
    _ ≤ _ := by
      rw [mul_add, mul_comm m E]
      refine add_le_add_left ?_ _
      rw [demand, demand, mul_sum, mul_sum]
      apply sum_le_sum
      intro i hi
      by_cases ht : X.Active i t
      · simp only [ht, ↓reduceIte, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hclass i hi).2 (wn _ hi _)
      · simp [ht]

/-- Temporary geometric height classes with estimates in the original
units. The guarantee applies to every destination and slot at once. -/
theorem weighted_rounding {I : Finset ι} {w : ι → δ → ℚ} {E H z : ℚ}
    (hh : 0 ≤ H) (hu : ∀ i ∈ I, X.height i ≤ H) (hz : 0 < z)
    (wn : ∀ i ∈ I, ∀ j, 0 ≤ w i j) (hE : 0 ≤ E) (hd : Discrepancy X I w E) :
    ∃ f : ι → δ, (∀ i ∈ I, 0 < w i (f i)) ∧ ∀ j t,
      demand X I (fun i => if f i = j then X.height i else 0) t ≤
        (1+z) * demand X I (fun i => X.height i * w i j) t + E * (H * (1+z)/z) := by
  classical
  have hc (i : ι) : ∃ n, i ∈ I →
      X.height i ≤ levelHeight H z n ∧ levelHeight H z n ≤ (1+z)*X.height i := by
    by_cases h : i ∈ I
    · obtain ⟨n, he⟩ := level_exists (X.pos i) (hu i h) hz
      exact ⟨n, fun _ => he⟩
    · exact ⟨0, fun he => False.elim (h he)⟩
  choose c hclass using hc
  let S := fun n => I.filter (fun i => c i = n)
  choose g hpos hround using fun n => hd (S n) (filter_subset _ _)
  let f := fun i => g (c i) i
  refine ⟨f, fun i hi => hpos (c i) i (mem_filter.mpr ⟨hi, rfl⟩), fun j t => ?_⟩
  have hs (n : ℕ) :
      demand X (S n) (fun i => if f i = j then X.height i else 0) t ≤
        (1+z) * demand X (S n) (fun i => X.height i * w i j) t + E * levelHeight H z n := by
    refine single_weighted X (by unfold levelHeight; positivity) ?_ ?_ ?_ _ _
    · intro i hi
      obtain ⟨h, e⟩ := mem_filter.mp hi
      exact e ▸ hclass i h
    · exact fun i hi => wn i (mem_filter.mp hi).1
    · intro d u
      rw [show demand X (S n) (fun i => if f i = d then 1 else 0) u =
          demand X (S n) (fun i => if g n i = d then 1 else 0) u by
        exact sum_congr rfl fun i hi => by simp [f, (mem_filter.mp hi).2]]
      exact hround n d u
  have combine (v : ι → ℚ) :
      ∑ n ∈ I.image c, demand X (S n) v t = demand X I v t :=
    sum_fiberwise_of_maps_to (g := c) (fun i hi => mem_image_of_mem c hi)
      (fun i => if X.Active i t then v i else 0)
  have he := sum_le_sum (s := I.image c) fun n _ => hs n
  rw [combine, sum_add_distrib, ← mul_sum, combine, ← mul_sum] at he
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left (level_sum hh hz _) hE) _)

/-- Constants in the comparison for gap groups. -/
theorem common_weighted [Fintype δ] [DecidableEq ι] {I : Finset ι} {w : δ → ℚ} {H a : ℚ}
    (hh : 0 ≤ H) (hu : ∀ i ∈ I, X.height i ≤ H) (ha : 0 < a) (ha' : a ≤ 1)
    (hn : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) :
    ∃ f : ι → δ, (∀ i ∈ I, 0 < w (f i)) ∧ ∀ j t,
      demand X I (fun i => if f i = j then X.height i else 0) t ≤
        (1+a/16) * demand X I (fun i => X.height i * w j) t + 136*H/a := by
  obtain ⟨f, hf, he⟩ := weighted_rounding X hh hu (show 0 < a/16 by positivity)
    (fun _ _ => hn) (by norm_num) (common_discrepancy X I w hn hs)
  refine ⟨f, hf, fun j t => (he j t).trans (add_le_add_right ?_ _)⟩
  field_simp
  nlinarith

end DSA.Sweep
