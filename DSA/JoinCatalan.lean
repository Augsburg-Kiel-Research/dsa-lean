/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGaps
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

@[expose] public section

/-!
# Counting insertion shapes

The product of Catalan numbers over gaps is a potential. Its sum
after inserting one address in a fixed nonempty gap equals the
previous potential. This accounts for all choices within the gap
without storing an explicit binary tree.
-/

namespace DSA.Join.Gaps
open Finset

variable {S : State} {g : Gap} {r U A : ℕ}

def weight (S : State) := ∏ g ∈ S, catalan g.2

theorem positive (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [catalan_succ]
    apply lt_of_lt_of_le _ (single_le_sum (f := fun i : Fin (n+1) =>
      catalan i.val * catalan (n-i.val)) (fun _ _ => Nat.zero_le _) (mem_univ 0))
    simpa using ih

theorem weight_pos (S : State) : 0 < weight S := prod_pos fun _ _ => positive _

theorem weight_step (hs : Separate S) (hg : g ∈ S) :
    ∑ d ∈ range g.2, weight (split S g d) ≤ weight S := by
  have he : ∑ d ∈ range g.2, catalan d * catalan (g.2-1-d) ≤ catalan g.2 := by
    cases g.2 with
    | zero => simp
    | succ n =>
      rw [catalan_succ',Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => catalan i * catalan j) n]
      exact le_rfl
  calc
    _ = ∑ d ∈ range g.2, (catalan d * catalan (g.2-1-d)) * weight (S.erase g) := by
      apply sum_congr rfl
      intro d hd
      have hl := mem_range.mp hd
      unfold weight split
      rw [prod_insert (by simp only [mem_insert,left_ne,absent hs hg (left_sub hl),or_self,not_false_eq_true]),
        prod_insert (absent hs hg (right_sub hl)),mul_assoc]
      rfl
    _ ≤ catalan g.2 * weight (S.erase g) := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ he
    _ = _ := mul_prod_erase _ (fun j => catalan j.2) hg

def cost (r U : ℕ) (g : Gap) := if r ∣ g.2 then 1 else U

theorem step (hr : 0 < r) (hu : 1 ≤ U) (hs : Separate S) (hg : g ∈ S) :
    ∑ d ∈ range g.2, (weight (split S g d) * U ^ capacity (split S g d) r) * U ≤
      (weight S * U ^ capacity S r) * cost r U g := by
  have hp (d : ℕ) (hd : d ∈ range g.2) :
      U ^ capacity (split S g d) r * U ≤ U ^ capacity S r * cost r U g := by
    have hc := capacity_split hr hs hg (mem_range.mp hd)
    by_cases h : r ∣ g.2
    · rw [ite_eq_left h] at hc
      rw [cost,ite_eq_left h,mul_one,← pow_succ]
      exact Nat.pow_le_pow_right hu hc
    · rw [ite_eq_right h] at hc
      rw [cost,ite_eq_right h]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu hc)
  simp only [mul_assoc]
  apply le_trans (sum_le_sum fun d hd => Nat.mul_le_mul_left _ (hp d hd))
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (weight_step hs hg)

theorem cost_sum (hc : S.card ≤ A*U) (hb : (crooked S r).card ≤ A) :
    ∑ g ∈ S, cost r U g ≤ 2*A*U := by
  calc
    _ ≤ ∑ g ∈ S, (1 + if ¬ r ∣ g.2 then U else 0) := by
      apply sum_le_sum
      intro g _
      by_cases h : r ∣ g.2 <;> simp [cost,h]
    _ = S.card + (crooked S r).card * U := by
      rw [sum_add_distrib,← sum_filter]
      simp [crooked]
    _ ≤ _ := by
      rw [mul_assoc,two_mul]
      exact Nat.add_le_add hc (Nat.mul_le_mul_right U hb)

end DSA.Join.Gaps
