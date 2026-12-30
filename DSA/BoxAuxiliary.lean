/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxFill
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Opening and paying for auxiliary boxes

Only inherited loads enter the construction. Destination choices are made
after packing. An opening is paid for from the difference between the
persistent destination capacities and the inherited assignment, with one
fixed error allowance at overflow for the entire recursion path.
-/

namespace DSA.Box.Auxiliary

open Finset

variable {ι : Type} {S : Finset ι} {w : ι → ℚ} {old : ℕ → ℚ}
    {B ε : ℚ} {k : ℕ}

def added (w : ι → ℚ) (S : Finset ι) (f : ι → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ S, if f i = j then w i else 0

theorem added_total {f : ι → ℕ} (h : ∀ i ∈ S, f i < k) :
    ∑ j ∈ range k, added w S f j = ∑ i ∈ S, w i := by
  unfold added
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [h i hi]

theorem added_insert [DecidableEq ι] {i : ι} (hi : i ∉ S) (f : ι → ℕ) (k j : ℕ) :
    added w (insert i S) (Function.update f i k) j =
      (if k = j then w i else 0) + added w S f j := by
  rw [added,sum_insert hi,Function.update_self]
  apply congrArg ((if k = j then w i else 0) + ·)
  apply sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (show l ≠ i by rintro rfl; contradiction)]

/-- Reserve the full weight of each newly assigned label in this call. -/
structure Extension (w : ι → ℚ) (S : Finset ι) (old : ℕ → ℚ)
    (k : ℕ) (B ε : ℚ) (n : ℕ) (f : ι → ℕ) : Prop where
  grows : k ≤ n
  count : n ≤ k + S.card
  bound : ∀ i ∈ S, f i < n
  fits : ∀ j < n, old j + added w S f j ≤ B
  open_cost : k < n →
    ((n : ℚ)-1)*(B-ε) ≤ (∑ j ∈ range k, old j) + ∑ i ∈ S, w i

theorem extend (hold : ∀ j < k, old j ≤ B) (hzero : ∀ j, k ≤ j → old j = 0)
    (hsmall : ε ≤ B) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ ε) :
    ∃ n f, Extension w S old k B ε n f := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨k,fun _ => 0,⟨le_rfl,by simp,by simp,
      fun j hj => by simpa [added] using hold j hj,by simp⟩⟩
  | @insert i S hi ih =>
    obtain ⟨n,f,hf⟩ := ih (fun i h => hw i (mem_insert_of_mem h))
    obtain ⟨hp,he⟩ := hw i (mem_insert_self _ _)
    by_cases h : ∃ j < n, old j + added w S f j + w i ≤ B
    · obtain ⟨j,hj,hfit⟩ := h
      refine ⟨n,Function.update f i j,⟨hf.grows,?_,?_,?_,?_⟩⟩
      · rw [card_insert_of_notMem hi]
        have := hf.count
        omega
      · intro l hl
        by_cases hli : l = i
        · simpa [hli] using hj
        rw [Function.update_of_ne hli]
        exact hf.bound _ ((mem_insert.mp hl).resolve_left hli)
      · intro l hl
        rw [added_insert hi]
        by_cases heq : j = l
        · subst l
          rw [ite_eq_left rfl]
          linarith
        · rw [ite_eq_right heq,zero_add]
          exact hf.fits l hl
      · intro hn
        rw [sum_insert hi]
        linarith [hf.open_cost hn]
    · refine ⟨n+1,Function.update f i n,⟨hf.grows.trans (Nat.le_succ n),?_,?_,?_,?_⟩⟩
      · rw [card_insert_of_notMem hi]
        have := hf.count
        omega
      · intro l hl
        by_cases hli : l = i
        · simp [hli]
        rw [Function.update_of_ne hli]
        exact (hf.bound _ ((mem_insert.mp hl).resolve_left hli)).trans (Nat.lt_succ_self _)
      · intro j hj
        rw [added_insert hi]
        by_cases heq : n = j
        · subst j
          have hz : added w S f n = 0 := by
            apply sum_eq_zero
            intro l hl
            exact ite_eq_right (hf.bound l hl).ne
          rw [hzero _ hf.grows,hz,ite_eq_left rfl,zero_add,add_zero]
          exact he.trans hsmall
        · rw [ite_eq_right heq,zero_add]
          exact hf.fits j (by omega)
      · intro _
        have hprev : ∀ j ∈ range n, B-ε ≤ old j + added w S f j := by
          intro j hj
          have hh : ¬ old j + added w S f j + w i ≤ B :=
            fun hx => h ⟨j,mem_range.mp hj,hx⟩
          linarith
        have hsum := sum_le_sum hprev
        rw [sum_add_distrib,added_total hf.bound,sum_const,card_range,nsmul_eq_mul] at hsum
        have hold' : ∑ j ∈ range n, old j = ∑ j ∈ range k, old j := by
          symm
          apply sum_subset (range_mono hf.grows)
          intro j _ hj
          exact hzero j (le_of_not_gt (fun h => hj (mem_range.mpr h)))
        rw [hold'] at hsum
        rw [sum_insert hi,Nat.cast_succ]
        linarith

theorem residual_bound {τ : ℚ} (ht : 0 < τ) (h1 : τ ≤ 1/1000) :
    (3/τ) * (2*(τ^3 + τ^40)) ≤ 7*τ^2 := by
  have h4 : τ^40 ≤ τ^4 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ τ^3 by positivity), (show 0 ≤ τ^3 by positivity)]

theorem opening_bound {τ C n : ℚ} (ht : 0 < τ) (h1 : τ ≤ 1/1000) (hn : 0 ≤ n)
    (hc : C ≤ 1) (hop : (n-1)*(τ^18 - τ^40) ≤ C + τ + 7*τ^2 + 7*τ^2) :
    n*τ^18 ≤ C + 3*τ := by
  have ht2 : τ^2 ≤ τ/1000 := by nlinarith
  have h18 : τ^18 ≤ τ^2 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  have h22 : τ^22 ≤ τ^2 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  have h40 : 0 ≤ τ^40 := by positivity
  have hn18 : 0 ≤ n*τ^18 := by positivity
  have hwrap : n*τ^40 ≤ (n*τ^18)*τ^2 := by
    calc
      _ = (n*τ^18)*τ^22 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h22 hn18
  have hsmall : τ^2 ≤ 1/4 := by linarith
  have htwo : n * τ^18 ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hsmall hn18
    linarith
  have := mul_le_mul_of_nonneg_right htwo (show 0 ≤ τ^2 by positivity)
  linarith

theorem Extension.price {τ C : ℚ} {n : ℕ} {f : ι → ℕ}
    (h : Extension w S old k (τ^18) (τ^40) n f)
    (ht : 0 < τ) (h1 : τ ≤ 1/1000) (hc : C ≤ 1)
    (hp : ∑ j ∈ range k, old j ≤ C + τ + 7*τ^2)
    (hr : ∑ i ∈ S, w i ≤ 7*τ^2) (hk : k < n) :
    (n:ℚ)*τ^18 ≤ C + 3*τ :=
  opening_bound ht h1 (Nat.cast_nonneg n) hc ((h.open_cost hk).trans (add_le_add hp hr))

variable {δ : Type} [Fintype δ]

/-- Every new box gets the same assignment. No part of the inherited
assignment changes in this operation. -/
theorem split_slack {cap spent : δ → ℚ} {m : ℕ} (hB : 0 ≤ B)
    (h : ∀ j, spent j ≤ cap j) (hm : 0 < m)
    (ht : (∑ j, spent j) + m * B ≤ ∑ j, cap j) :
    ∃ b : δ → ℚ, (∀ j, 0 ≤ b j) ∧ (∑ j, b j) = B ∧
      (∀ j, spent j + m * b j ≤ cap j) ∧
      (∀ j, spent j = cap j → b j = 0) := by
  let slack := fun j => cap j - spent j
  let total := ∑ j, slack j
  have h0 (j : δ) : 0 ≤ slack j := sub_nonneg.mpr (h j)
  have hsum : (m:ℚ) * B ≤ total := by
    unfold total slack
    rw [sum_sub_distrib]
    linarith
  by_cases hb : B = 0
  · subst B
    exact ⟨fun _ => 0,by simp,by simp,by simpa using h,by simp⟩
  have hpos : 0 < total := (mul_pos (by exact_mod_cast hm) (lt_of_le_of_ne hB (Ne.symm hb))).trans_le hsum
  refine ⟨fun j => B / total * slack j,fun j => mul_nonneg (div_nonneg hB hpos.le) (h0 j),?_,?_,?_⟩
  · rw [← mul_sum]
    exact div_mul_cancel₀ _ hpos.ne'
  · intro j
    have hfrac : (m:ℚ)*(B/total) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one hpos).mpr hsum
    rw [← mul_assoc]
    have := mul_le_of_le_one_left (h0 j) hfrac
    unfold slack at *
    linarith
  · intro j he
    simp [slack,he]

end DSA.Box.Auxiliary
