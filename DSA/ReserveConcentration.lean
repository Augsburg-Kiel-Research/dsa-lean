/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveFixing
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# A finite concentration argument for simultaneous fixing

For a mean-zero row contribution x in [-1,1], use the factor
1 + ξ x/4. The expected product of all factors is one. On an upper-tail
event its value is at least (1 + ξ²/8)^m, as seen by pairing each
factor with 1 + ξ(ξ-x)/4 and applying the arithmetic-geometric mean
inequality to the latter. This argument works over the rationals.
-/

@[expose] public section

namespace DSA.Reserve.Fixing

open Finset

variable {K I V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A form of the arithmetic-geometric mean inequality valid over any
ordered field. Merge a factor above one with a factor below one. -/
theorem product_bound (s : Finset I) (f : I → K) (hn : ∀ i ∈ s, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i ≤ (s.card : K)) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, f i ≤ 1
    · exact prod_le_one₀ hn h
    push Not at h
    obtain ⟨i,hi,hi'⟩ := h
    have low : ∃ j ∈ s, f j < 1 := by
      by_contra! h
      have hh := sum_lt_sum (s := s) h ⟨i,hi,hi'⟩
      simp only [sum_const, nsmul_eq_mul, mul_one] at hh
      exact (not_lt.mpr hs) hh
    obtain ⟨j,hj,hj'⟩ := low
    have hne : j ≠ i := fun h => (not_lt.mpr hi'.le) (h ▸ hj')
    let g (x : I) := if x = j then f i * f j else f x
    have hm : j ∈ s.erase i := mem_erase.mpr ⟨hne,hj⟩
    have hg : ∀ x ∈ s.erase i, 0 ≤ g x := by
      intro x hx
      unfold g
      split
      · exact mul_nonneg (hn i hi) (hn j hj)
      · exact hn x (mem_of_mem_erase hx)
    have hsum : ∑ x ∈ s.erase i, g x ≤ ((s.erase i).card : K) := by
      have e : ∑ x ∈ (s.erase i).erase j, g x = ∑ x ∈ (s.erase i).erase j, f x := by
        apply sum_congr rfl
        intro x hx
        exact ite_eq_right (mem_erase.mp hx).1
      have hf := sum_erase_add _ f hi
      have hf' := sum_erase_add _ f hm
      have hg' := sum_erase_add _ g hm
      rw [e, show g j = f i * f j by simp [g]] at hg'
      have hcard : ((s.erase i).card : K) + 1 = s.card := by
        exact_mod_cast card_erase_add_one hi
      linarith [mul_nonneg (sub_nonneg.mpr hi'.le) (sub_nonneg.mpr hj'.le)]
    have he : ∏ x ∈ (s.erase i).erase j, g x = ∏ x ∈ (s.erase i).erase j, f x := by
      apply prod_congr rfl
      intro x hx
      exact ite_eq_right (mem_erase.mp hx).1
    apply le_trans _ (ih _ (erase_ssubset hi) g hg hsum)
    rw [← prod_erase_mul _ f hi, ← prod_erase_mul _ f hm, ← prod_erase_mul _ g hm,
      he, show g j = f i * f j by simp [g]]
    exact le_of_eq (by ring)

def factor (ξ x : K) := 1 + ξ * x / 4

def companion (ξ x : K) := 1 + ξ * (ξ - x) / 4

theorem pair_bounds {ξ x : K} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hx : -1 ≤ x) (hx' : x ≤ 1) :
    0 ≤ factor ξ x ∧ 0 ≤ companion ξ x ∧
      1 + ξ^2/8 ≤ factor ξ x * companion ξ x := by
  unfold factor companion
  have hm := mul_le_mul_of_nonneg_left hx hξ
  have hm' := mul_le_mul_of_nonneg_left hx' hξ
  have h₁ : 0 ≤ 2 + ξ*x - x^2 := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_⟩
  linarith [mul_nonneg (sq_nonneg ξ) h₁]

variable [Fintype I]

theorem large_product {ξ : K} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (x : I → K)
    (hx : ∀ i, -1 ≤ x i) (hx' : ∀ i, x i ≤ 1)
    (ht : (Fintype.card I : K) * ξ ≤ ∑ i, x i) :
    (1 + ξ^2/8)^Fintype.card I ≤ ∏ i, factor ξ (x i) := by
  have hn := fun i => pair_bounds hξ hξ' (hx i) (hx' i)
  have hc : ∏ i, companion ξ (x i) ≤ 1 := by
    apply product_bound univ _ (fun i _ => (hn i).2.1)
    simp only [companion, div_eq_mul_inv, sum_add_distrib, ← sum_mul, ← mul_sum,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_left ht hξ]
  have hp := prod_le_prod₀ (s := univ) (fun _ _ => show 0 ≤ 1 + ξ^2/8 by positivity)
    (fun i _ => (hn i).2.2)
  rw [prod_const, card_univ, prod_mul_distrib] at hp
  exact hp.trans (mul_le_of_le_one_right (prod_nonneg fun i _ => (hn i).1) hc)

variable [Fintype V] [DecidableEq I]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expectation (ξ : K) (z : I → V → K) (h : ∀ i, ∑ v, z i v = 0) :
    (∑ y : I → V, ∏ i, factor ξ (z i (y i))) = (Fintype.card (I → V) : K) := by
  rw [← Fintype.prod_sum (fun (i : I) (v : V) => factor ξ (z i v))]
  simp only [factor, div_eq_mul_inv, sum_add_distrib, ← sum_mul, ← mul_sum,
    h, mul_zero, zero_mul, add_zero, sum_const, nsmul_eq_mul, mul_one, card_univ,
    prod_const, Fintype.card_fun, Nat.cast_pow]

/-- A one-sided test fails on at most the reciprocal of the indicated
factor of the full assignments. -/
theorem concentration (ξ : K) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (z : I → V → K) (h : ∀ i, ∑ v, z i v = 0)
    (hlo : ∀ i v, -1 ≤ z i v) (hhi : ∀ i v, z i v ≤ 1)
    (bad : (I → V) → Bool)
    (hbad : ∀ y, bad y → (Fintype.card I : K) * ξ ≤ ∑ i, z i (y i)) :
    (failures bad : K) * (1 + ξ^2/8)^Fintype.card I ≤ (Fintype.card (I → V) : K) := by
  rw [← expectation ξ z h, failures, Nat.cast_sum, sum_mul]
  apply sum_le_sum
  intro y _
  by_cases hy : bad y
  · rw [ite_eq_left hy, Nat.cast_one, one_mul]
    exact large_product hξ hξ' _ (fun i => hlo i _) (fun i => hhi i _) (hbad y hy)
  · rw [ite_eq_right hy, Nat.cast_zero, zero_mul]
    exact prod_nonneg fun i _ => (pair_bounds hξ hξ' (hlo i _) (hhi i _)).1

/-- Transpose the independent random variables. Grouping by rows is
convenient for the tail estimate and grouping by local boundary groups
is convenient for fixing. -/
def transpose (G I V : Type*) : (G → I → V) ≃ (I → G → V) where
  toFun x i g := x g i
  invFun x g i := x i g
  left_inv _ := rfl
  right_inv _ := rfl

variable {G E J : Type*} [Fintype G] [DecidableEq G] [Fintype E] [Fintype J]

theorem row_concentration (ξ : K) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (z : I → (G → V) → K) (h : ∀ i, ∑ v, z i v = 0)
    (hlo : ∀ i v, -1 ≤ z i v) (hhi : ∀ i v, z i v ≤ 1)
    (bad : (G → I → V) → Bool)
    (hbad : ∀ y, bad y → (Fintype.card I : K) * ξ ≤ ∑ i, z i (fun g => y g i)) :
    (failures bad : K) * (1 + ξ^2/8)^Fintype.card I ≤ (Fintype.card (G → I → V) : K) := by
  let e := transpose G I V
  have he : failures bad = failures (fun y => bad (e.symm y)) := by
    unfold failures
    exact (e.symm.sum_comp (fun y => if bad y then 1 else (0 : ℕ))).symm
  rw [he, Fintype.card_congr e]
  exact concentration ξ hξ hξ' z h hlo hhi _ (fun y hy => hbad (e.symm y) hy)

/-- A finite family of tests for one event. Signed deviations can be
represented by two tests with opposite row contributions. -/
structure Tests (K G I V J : Type*) [Field K] [LinearOrder K]
    [Fintype G] [DecidableEq G] [Fintype I] [Fintype V]
    (ξ : K) (bad : (G → I → V) → Bool) where
  score : J → I → (G → V) → K
  zero : ∀ j i, ∑ v, score j i v = 0
  lo : ∀ j i v, -1 ≤ score j i v
  hi : ∀ j i v, score j i v ≤ 1
  fail : ∀ y, bad y → ∃ j, (Fintype.card I : K) * ξ ≤ ∑ i, score j i (fun g => y g i)

theorem Tests.union_bound {ξ : K} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    {bad : (G → I → V) → Bool} (T : Tests K G I V J ξ bad) :
    (failures bad : K) * (1 + ξ^2/8)^Fintype.card I ≤
      (Fintype.card J : K) * Fintype.card (G → I → V) := by
  let f (j : J) (y : G → I → V) :=
    decide ((Fintype.card I : K) * ξ ≤ ∑ i, T.score j i (fun g => y g i))
  have sub : failures bad ≤ ∑ j, failures (f j) := by
    unfold failures
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    by_cases h : bad y
    · obtain ⟨j,hj⟩ := T.fail y h
      rw [ite_eq_left h]
      apply le_trans _ (single_le_sum (f := fun j => if f j y then 1 else (0 : ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ j))
      simp [f,hj]
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sub) (by positivity)).trans
  rw [Nat.cast_sum, sum_mul]
  have each (j : J) := row_concentration ξ hξ hξ' (T.score j) (T.zero j)
    (T.lo j) (T.hi j) (f j) (fun _ hy => of_decide_eq_true hy)
  apply (sum_le_sum (s := univ) (fun j _ => each j)).trans
  rw [sum_const, card_univ, nsmul_eq_mul]

end DSA.Reserve.Fixing
