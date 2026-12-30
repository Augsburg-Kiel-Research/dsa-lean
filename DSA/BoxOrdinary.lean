/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRanks
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Ordinary groups in a weighted cohort

We rank all members in each endpoint order before reserving the two extreme
parts. The union of the two initial segments can overlap. It suffices that
each ordinary member has at least the threshold rank in both orders.
-/

namespace DSA.Box

open Finset

variable {ι : Type} (X : Instance ι) (A : Finset ι)

structure Ranks where
  left : ι → ℚ
  right : ι → ℚ
  first : Ranked X A X.start left
  last : Ranked X A (fun i => -X.stop i) right

theorem ranks_exist : Nonempty (Ranks X A) := by
  obtain ⟨l,hl⟩ := ranked X A X.start
  obtain ⟨r,hr⟩ := ranked X A (fun i => -X.stop i)
  exact ⟨⟨l,r,hl,hr⟩⟩

namespace Ranks

variable {X A} (r : Ranks X A) (q d : ℚ)

/-- Weight q is set aside at each extreme, up to the last member's height. -/
def residual := A.filter (fun i => r.left i < q ∨ r.right i < q)

def ordinary := A.filter (fun i => q ≤ r.left i ∧ q ≤ r.right i)

def index (i : ι) := (⌊r.left i / d⌋₊,⌊r.right i / d⌋₊)

def groups := (r.ordinary q).image (r.index d)

/-- An index contributes if one of its members is active. For a common-slot
cohort this is also the condition that its hull is active. -/
def present (t : ℚ) := ((r.ordinary q).filter (fun i => X.Active i t)).image (r.index d)

def missing (t : ℚ) := (r.ordinary q).filter
  (fun i => r.index d i ∈ r.present q d t ∧ ¬ X.Active i t)

theorem partition [DecidableEq ι] :
    Disjoint (r.ordinary q) (r.residual q) ∧ r.ordinary q ∪ r.residual q = A := by
  constructor
  · rw [disjoint_left]
    intro i hi hj
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
    exact (mem_filter.mp hj).2.elim hl.not_gt hr.not_gt
  · ext i
    simp [ordinary,residual]
    by_cases h : i ∈ A
    · simp [h]; grind
    · simp [h]

variable {q d} {ε m t : ℚ}

theorem residual_le (hq : 0 ≤ q) (he : 0 ≤ ε) (hh : ∀ i ∈ A, X.height i ≤ ε) :
    ∑ i ∈ r.residual q, X.height i ≤ 2*(q+ε) := by
  classical
  let L := A.filter (fun i => r.left i < q)
  let R := A.filter (fun i => r.right i < q)
  have heq : r.residual q = L ∪ R := by
    ext i
    simp [residual,L,R,and_or_left]
  have hl : ∑ i ∈ L, X.height i ≤ q+ε :=
    r.first.initial (filter_subset _ _) hq he
      (fun i hi => hh i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have hr : ∑ i ∈ R, X.height i ≤ q+ε :=
    r.last.initial (filter_subset _ _) hq he
      (fun i hi => hh i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  rw [heq,two_mul]
  have him := sum_union_inter (s₁ := L) (s₂ := R) (f := X.height)
  have hn : 0 ≤ ∑ j ∈ L ∩ R, X.height j := sum_nonneg fun j _ => (X.pos j).le
  linarith

theorem group_count (hd : 0 < d) (hA : ∑ i ∈ A, X.height i ≤ 1) (q : ℚ) :
    ((r.groups q d).card : ℚ) ≤ (1/d+1)^2 := by
  let S := range (⌊1/d⌋₊+1)
  have mem (i : ι) (hi : i ∈ A) {f y : ι → ℚ} (hy : Ranked X A f y) :
      ⌊y i/d⌋₊ ∈ S := by
    have hu := (le_add_of_nonneg_right (X.pos i).le).trans ((hy.high i hi).trans hA)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hu hd.le)))
  have inc : r.groups q d ⊆ S ×ˢ S := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    have h := (mem_filter.mp hi).1
    exact mem_product.mpr ⟨mem i h r.first,mem i h r.last⟩
  have hc : ((r.groups q d).card : ℚ) ≤ ((S ×ˢ S).card : ℚ) := by
    exact_mod_cast card_le_card inc
  rw [card_product,Nat.cast_mul] at hc
  have hn : (S.card : ℚ) ≤ 1/d+1 := by
    unfold S
    rw [card_range,Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  rw [sq]
  exact hc.trans (mul_self_le_mul_self (Nat.cast_nonneg _) hn)

theorem active_mass (hc : ∀ i ∈ A, X.Active i m) (hp : (r.present q d t).Nonempty) :
    q ≤ ∑ i ∈ A with X.Active i t, X.height i := by
  obtain ⟨_,hg⟩ := hp
  obtain ⟨i,hi,_⟩ := mem_image.mp hg
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
  rcases le_total t m with ht | ht
  · exact hl.trans (r.first.prefix (filter_subset _ _) hi (fun j hj he =>
      mem_filter.mpr ⟨hj, he.trans ha.1,ht.trans_lt (hc j hj).2⟩))
  · exact hr.trans (r.last.prefix (filter_subset _ _) hi (fun j hj he =>
      mem_filter.mpr ⟨hj,(hc j hj).1.trans ht,ha.2.trans_le (neg_le_neg_iff.mp he)⟩))

theorem missing_le (hc : ∀ i ∈ A, X.Active i m) (hd : 0 < d) (he : 0 ≤ ε)
    (hh : ∀ i ∈ A, X.height i ≤ ε) (q t : ℚ) :
    ∑ i ∈ r.missing q d t, X.height i ≤ d + ε := by
  let S := r.missing q d t
  have inc : S ⊆ A :=
    fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1
  have hs (i : ι) (hi : i ∈ S) : ∃ j ∈ A, r.index d i = r.index d j ∧ X.Active j t := by
    obtain ⟨j,hj,hij⟩ := mem_image.mp (mem_filter.mp hi).2.1
    obtain ⟨hj,ht⟩ := mem_filter.mp hj
    exact ⟨j,(mem_filter.mp hj).1,hij.symm,ht⟩
  rcases le_total t m with ht | ht
  · apply Exists.elim (r.first.mixed hd (S := S) (fun _ hi => inc hi) ?_)
      (fun k hk => r.first.bucket inc hd he (fun i hi => hh i (inc hi)) k hk)
    intro i hi
    obtain ⟨j,hj,heq,ha⟩ := hs i hi
    refine ⟨j,hj,congrArg Prod.fst heq,fun l hl => ?_⟩
    exact ha.1.trans_lt (lt_of_not_ge (fun h => (mem_filter.mp hl).2.2
      ⟨h,ht.trans_lt (hc l (inc hl)).2⟩))
  · apply Exists.elim (r.last.mixed hd (S := S) (fun _ hi => inc hi) ?_)
      (fun k hk => r.last.bucket inc hd he (fun i hi => hh i (inc hi)) k hk)
    intro i hi
    obtain ⟨j,hj,heq,ha⟩ := hs i hi
    refine ⟨j,hj,congrArg Prod.snd heq,fun l hl => ?_⟩
    exact neg_lt_neg ((le_of_not_gt (fun h => (mem_filter.mp hl).2.2
      ⟨(hc l (inc hl)).1.trans ht,h⟩)).trans_lt ha.2)

/-- Charge all ordinary losses against the active height of this cohort.
These inequalities can be summed directly over calls and depths. -/
theorem estimates {τ : ℚ} (ht : 0 < τ) (h1 : τ ≤ 1) (hc : ∀ i ∈ A, X.Active i m)
    (hA : ∑ i ∈ A, X.height i ≤ 1) (hh : ∀ i ∈ A, X.height i ≤ τ^40) (t : ℚ) :
    (∑ i ∈ r.missing (τ^3) (τ^6) t, X.height i) ≤
        2*τ^3 * (∑ i ∈ A with X.Active i t, X.height i) ∧
    ((r.present (τ^3) (τ^6) t).card : ℚ) * τ^18 ≤
        4*τ^3 * (∑ i ∈ A with X.Active i t, X.height i) := by
  let G := r.present (τ^3) (τ^6) t
  let a := ∑ i ∈ A with X.Active i t, X.height i
  have ha : 0 ≤ a := sum_nonneg fun i _ => (X.pos i).le
  by_cases hn : G.Nonempty
  · have hlo : τ^3 ≤ a := r.active_mass hc hn
    have hu := r.missing_le hc (show 0 < τ^6 by positivity) (by positivity) hh (τ^3) t
    have h40 : τ^40 ≤ τ^6 := pow_le_pow_of_le_one ht.le h1 (by decide)
    have h6 : τ^6 ≤ 1 := pow_le_one₀ ht.le h1
    have inc : G ⊆ r.groups (τ^3) (τ^6) := image_mono _ (filter_subset _ _)
    have hcard : (G.card : ℚ) ≤ (1/τ^6+1)^2 :=
      (Nat.cast_le.mpr (card_le_card inc)).trans (r.group_count (by positivity) hA _)
    have hwidth : 1/τ^6+1 ≤ 2/τ^6 := by
      field_simp
      linarith
    constructor
    · apply hu.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*τ^3 by positivity))
      linarith
    · apply le_trans (mul_le_mul_of_nonneg_right
        (hcard.trans (pow_le_pow_left₀ (by positivity) hwidth 2)) (by positivity : 0 ≤ τ^18))
      apply le_trans _ (mul_le_mul_of_nonneg_left hlo (show 0 ≤ 4*τ^3 by positivity))
      exact le_of_eq (by field_simp; norm_num)
  · have he : G = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hm : r.missing (τ^3) (τ^6) t = ∅ := by
      ext i
      have hh : r.present (τ^3) (τ^6) t = ∅ := he
      simp [missing,hh]
    have hG : r.present (τ^3) (τ^6) t = ∅ := he
    rw [hm,hG,card_empty,Nat.cast_zero,zero_mul,sum_empty]
    exact ⟨mul_nonneg (by positivity) ha,mul_nonneg (by positivity) ha⟩

end Ranks

/-- An arbitrary number of disjoint cohorts. The only global hypothesis
on this slot is that the sum of their active heights is at most one. -/
theorem ordinary_totals {κ : Type} [Fintype κ] {τ : ℚ}
    (ht : 0 < τ) (h1 : τ ≤ 1) (sets : κ → Finset ι) (r : ∀ j, Ranks X (sets j))
    (piv : κ → ℚ) (hc : ∀ j, ∀ i ∈ sets j, X.Active i (piv j))
    (hA : ∀ j, ∑ i ∈ sets j, X.height i ≤ 1)
    (hh : ∀ j, ∀ i ∈ sets j, X.height i ≤ τ^40) (t : ℚ)
    (hs : (∑ j, ∑ i ∈ sets j with X.Active i t, X.height i) ≤ 1) :
    (∑ j, ∑ i ∈ (r j).missing (τ^3) (τ^6) t, X.height i) ≤ 2*τ^3 ∧
    (∑ j, (((r j).present (τ^3) (τ^6) t).card : ℚ) * τ^18) ≤ 4*τ^3 := by
  have h (j : κ) := (r j).estimates ht h1 (hc j) (hA j) (hh j) t
  constructor
  · apply le_trans (sum_le_sum (fun j _ => (h j).1))
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hs
  · apply le_trans (sum_le_sum (fun j _ => (h j).2))
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hs

end DSA.Box
