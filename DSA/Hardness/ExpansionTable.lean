/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ExpansionFamily
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
## Size of the intermediate rotation tables

For each fiber of size at least two the tables include every dart
at every level up to the one used by the contraction. Summing over
the fibers gives at most twice as many entries as the number of
darts in the final regular graphs. This is a count of table entries.
-/

namespace DSA.Hardness.Expansion
open Triples Triples.OccurrenceOrder Finset

variable {b d n M V : ℕ}

def layers (b n : ℕ) := if 1 < n then level b n+1 else 0

abbrev Entry (b d n : ℕ) :=
  Σ i : Fin (layers b n), Fin (b^(i.val+1)) × Fin d

def Sequence.read (s : Sequence b d) (x : Entry b d n) : Entry b d n :=
  ⟨x.1,s.next x.1.val x.2⟩

private theorem geometric (hb : 1 < b) (i : ℕ) :
    (∑ j ∈ range i, b^(j+1)) ≤ 2*b^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : 2*b^i ≤ b^(i+1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_right _ hb
    rw [sum_range_succ]
    omega

theorem entry_bound (hb : 1 < b) (d n : ℕ) :
    Fintype.card (Entry b d n) ≤ 2*n*(b*d) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [← sum_mul]
  have low : (∑ j : Fin (layers b n), b^(j.val+1)) ≤ 2*(b*n) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => b^(j+1))]
    unfold layers
    split
    · rename_i hn
      exact (geometric hb _).trans (Nat.mul_le_mul_left 2 (level_size hb hn).2)
    · simp
  exact (Nat.mul_le_mul_right d low).trans_eq (by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm b n d])

abbrev Tables (F : Formula M V) (b d : ℕ) :=
  Σ x : Fin V, Entry b d (positions F x).card

theorem tables_bound (F : Formula M V) (hb : 1 < b) (d : ℕ) :
    Fintype.card (Tables F b d) ≤ 2*(M*3)*(b*d) := by
  have count : (∑ x, (positions F x).card) = M*3 := by
    have := Fintype.card_congr (enumerate F)
    simpa only [Fintype.card_sigma, Occ, Fintype.card_prod, Fintype.card_fin] using this
  rw [Fintype.card_sigma]
  refine (sum_le_sum (s:=univ) (fun x _ => entry_bound hb d (positions F x).card)).trans_eq ?_
  rw [← sum_mul, ← mul_sum, count]

end DSA.Hardness.Expansion
