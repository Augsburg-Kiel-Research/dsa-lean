/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeats
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Divisible reserve for tiny long requests

The maximum load over the child is attained at one of its slots. Keep
the unused fraction of every old source. Refill the reserve using exactly
the requests present at that maximizing slot. A covering request provides
a virtual placement, a partially covering one incurs extra overflow.
-/

namespace DSA.Sweep.Seats

open Finset

variable {ι δ : Type} [DecidableEq δ] [Fintype δ] (X : Instance ι)

/-- Amount charged to each source by an individual tiny request. -/
def portion (f : ℚ) (z : δ → ℚ) (i : ι) (d : δ) := X.height i / f * z d

def value (z w : δ → ℚ) := ∑ d, z d * w d

def tinyUse (A : Finset ι) (f : ℚ) (z w : δ → ℚ) (t : ℚ) :=
  ∑ i ∈ active X A t, value (portion X f z i) w

structure Stock (f : ℚ) (z : δ → ℚ) : Prop where
  nonneg : ∀ d, 0 ≤ z d
  total : ∑ d, z d = f

variable {X} {A : Finset ι} {f : ℚ} {z : δ → ℚ}

theorem Stock.root (hf : 0 ≤ f) (overflow : δ) :
    Stock f (fun d => if d = overflow then f else 0) := by
  refine ⟨fun d => ?_, by simp⟩
  split <;> first | exact hf | exact le_rfl

omit [DecidableEq δ] in
theorem Stock.portion_sum (hz : Stock f z) (hf : 0 < f) (i : ι) :
    ∑ d, portion X f z i d = X.height i := by
  rw [show (∑ d, portion X f z i d) = X.height i / f * ∑ d, z d by
    rw [mul_sum]; rfl, hz.total, div_mul_cancel₀ _ hf.ne']

omit [DecidableEq δ] in
theorem Stock.value_nonneg (hz : Stock f z) {w : δ → ℚ} (hw : ∀ d, 0 ≤ w d) :
    0 ≤ value z w := sum_nonneg fun d _ => mul_nonneg (hz.nonneg d) (hw d)

omit [DecidableEq δ] in
theorem tinyUse_eq (X : Instance ι) (A : Finset ι) (f : ℚ) (z w : δ → ℚ) (t : ℚ) :
    tinyUse X A f z w t = ((∑ i ∈ active X A t, X.height i) / f) * value z w := by
  unfold tinyUse value portion
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]

omit [DecidableEq δ] in
theorem Stock.use_le (hz : Stock f z) (hf : 0 < f)
    (bound : ∀ t, ∑ i ∈ active X A t, X.height i ≤ f)
    (t : ℚ) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    tinyUse X A f z w t ≤ value z w := by
  rw [tinyUse_eq]
  exact mul_le_of_le_one_left (hz.value_nonneg hw) ((div_le_one hf).mpr (bound t))

theorem Stock.child (hz : Stock f z) (hf : 0 < f)
    (bound : ∀ t, ∑ i ∈ active X A t, X.height i ≤ f)
    (V : Finset ℚ) (hn : V.Nonempty) (virtual : ι → δ) (overflow : δ) :
    ∃ z' : δ → ℚ, Stock f z' ∧
      (∀ d, 0 < z' d → 0 < z d ∨ d = overflow ∨ ∃ i ∈ A, covers X V i ∧ d = virtual i) ∧
      ∀ t ∈ V, ∀ w : δ → ℚ, (∀ d, 0 ≤ w d) →
      tinyUse X A f z w t + value z' w ≤ value z w +
      ∑ i ∈ touching X A V, X.height i * w (if covers X V i then virtual i else overflow) := by
  obtain ⟨u, hu, hm⟩ := exists_max_image V (fun t => ∑ i ∈ active X A t, X.height i) hn
  let E := active X A u
  let M := ∑ i ∈ E, X.height i
  have hM : M ≤ f := bound u
  have hle : 0 ≤ 1 - M/f := sub_nonneg.mpr ((div_le_one hf).mpr hM)
  let r := fun i => if covers X V i then virtual i else overflow
  let z' := fun d => (1 - M/f) * z d + ∑ i ∈ E, if r i = d then X.height i else 0
  refine ⟨z', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d
    refine add_nonneg (mul_nonneg hle (hz.nonneg d)) (sum_nonneg fun i _ => ?_)
    split <;> first | exact (X.pos i).le | exact le_rfl
  · unfold z'
    rw [sum_add_distrib, ← mul_sum, hz.total, sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    change (1-M/f)*f + M = f
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hf.ne', sub_add_cancel]
  · intro d hd
    by_cases h : 0 < z d
    · exact Or.inl h
    have hz0 : z d = 0 := le_antisymm (not_lt.mp h) (hz.nonneg d)
    simp only [z', hz0, mul_zero, zero_add] at hd
    obtain ⟨i, hi, he⟩ := exists_ne_zero_of_sum_ne_zero hd.ne'
    have hrd : r i = d := by by_contra hn; simp [hn] at he
    by_cases cover : covers X V i
    · exact Or.inr (Or.inr ⟨i, (mem_filter.mp hi).1, cover, by simpa [r,cover] using hrd.symm⟩)
    · exact Or.inr (Or.inl (by simpa [r,cover] using hrd.symm))
  · intro t ht w hw
    have hu' : tinyUse X A f z w t ≤ M/f * value z w := by
      rw [tinyUse_eq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hm _ ht) hf.le)
        (hz.value_nonneg hw)
    have hv : value z' w = (1-M/f) * value z w + ∑ i ∈ E, X.height i * w (r i) := by
      unfold value z'
      simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc, ← mul_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [ite_mul]
    have hsub : E ⊆ touching X A V := by
      intro i hi
      obtain ⟨hi', hit⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi', u, hu, hit⟩
    have he := sum_le_sum_of_subset_of_nonneg (f := fun i => X.height i * w (r i)) hsub
      (fun i _ _ => mul_nonneg (X.pos i).le (hw _))
    rw [hv]
    unfold r at he ⊢
    linarith

end DSA.Sweep.Seats
