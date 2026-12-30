/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCatalan

@[expose] public section

/-!
# Candidate insertion orders

The catalog lists all orders compatible with the bound A on the
number of gaps of nonzero remainder. At most H/r full aligned gaps
can be chosen along any history, since each such insertion consumes
a unit of capacity.
-/

namespace DSA.Join.Gaps
open Finset

def words (r A U : ℕ) : ℕ → State → Finset (List ℕ)
  | 0, _ => {[]}
  | n+1, S =>
    if S.card ≤ A*U ∧ (crooked S r).card ≤ A then
      S.biUnion fun g => (range g.2).biUnion fun d =>
        (words r A U n (split S g d)).image (List.cons (g.1+d))
    else ∅

variable {S : State} {r U A : ℕ}

theorem count (hr : 0 < r) (hu : 1 ≤ U) (n : ℕ) (hs : Separate S) :
    (words r A U n S).card ≤ weight S * U ^ capacity S r * (2*A)^n := by
  induction n generalizing S with
  | zero =>
    rw [words,card_singleton,pow_zero,mul_one]
    exact Nat.mul_pos (weight_pos S) (Nat.pow_pos hu)
  | succ n ih =>
    rw [words]
    split
    case isFalse => simp
    case isTrue h =>
      apply (Nat.mul_le_mul_right_iff hu).mp
      rw [pow_succ]
      have h₀ (g : Gap) (hg : g ∈ S) :
          ((range g.2).biUnion fun d =>
            (words r A U n (split S g d)).image (List.cons (g.1+d))).card * U ≤
            weight S * U ^ capacity S r * cost r U g * (2*A)^n := by
        apply (Nat.mul_le_mul_right U card_biUnion_le).trans
        rw [sum_mul]
        apply le_trans _ (Nat.mul_le_mul_right _ (step hr hu hs hg))
        rw [sum_mul]
        apply sum_le_sum
        intro d hd
        rw [mul_right_comm _ U]
        exact Nat.mul_le_mul_right U
          (card_image_le.trans (ih (separate_split hs hg (mem_range.mp hd))))
      apply (Nat.mul_le_mul_right U card_biUnion_le).trans
      rw [sum_mul]
      apply (sum_le_sum h₀).trans
      rw [← sum_mul,← mul_sum]
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cost_sum h.1 h.2))).trans
      exact le_of_eq (by ring)

def start (H : ℕ) : State := {(0,H)}

theorem start_separate (H : ℕ) : Separate (start H) := by
  simp [Separate,start]

theorem start_count (hr : 0 < r) (hu : 1 ≤ U) (n H : ℕ) :
    (words r A U n (start H)).card ≤ 4^H * U^(H/r) * (2*A)^n := by
  apply (count hr hu n (start_separate H)).trans
  simp only [weight,start,prod_singleton,capacity,sum_singleton]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((catalan_eq_centralBinom_div H).le.trans
    ((Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _))))

end DSA.Join.Gaps
