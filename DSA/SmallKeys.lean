/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallRound

@[expose] public section

/-!
# Grouping keys for band zero

We enumerate all q candidate middle factors for each terminal factor,
including 1. Empty classes are harmless and this keeps the loops uniform.
-/
namespace DSA.Box.Fine
open DSA.Small (domain interval factors)
open Finset

def ends (q : ℕ) := 1 :: interval q
def indices (q d c : ℕ) :=
  (List.range (4*q^3)).filter fun m =>
    decide (2*q^3 - 1 ≤ m ∧ m ≤ 4*q^3 - 2 ∧ endKey q m = d ∧ midKey q m = c)

def endSet (q : ℕ) := insert 1 (factors q)
def byEnd (q d : ℕ) := (domain q).filter fun m => endKey q m = d
def byPair (q d c : ℕ) := (byEnd q d).filter fun m => midKey q m = c

variable {q d c m : ℕ} {h : ℚ}

theorem interval_nodup (q : ℕ) : (interval q).Nodup :=
  (List.nodup_range).map (fun _ _ he => Nat.add_left_cancel he)

theorem interval_set (q : ℕ) : (interval q).toFinset = factors q := by
  ext i
  exact List.mem_toFinset.trans Small.mem_interval

theorem ends_set (q : ℕ) : (ends q).toFinset = endSet q := by
  rw [ends,List.toFinset_cons,interval_set,endSet]

theorem ends_nodup (hq : 2 ≤ q) : (ends q).Nodup := by
  rw [ends,List.nodup_cons]
  exact ⟨fun h => by have := (Small.mem_factors.mp (Small.mem_interval.mp h)).1; omega,
    interval_nodup q⟩

theorem indices_nodup (q d c : ℕ) : (indices q d c).Nodup := List.nodup_range.filter _

theorem mem_indices :
    m ∈ indices q d c ↔ m ∈ domain q ∧ endKey q m = d ∧ midKey q m = c := by
  simp only [indices,List.mem_filter,List.mem_range,decide_eq_true_eq,Small.mem_domain]
  tauto

theorem indices_set (q d c : ℕ) : (indices q d c).toFinset = byPair q d c := by
  ext m
  simp only [List.mem_toFinset,mem_indices,byPair,byEnd,mem_filter]
  tauto

theorem end_bounds (hq : 2 ≤ q) (hd : d ∈ ends q) : 0 < d ∧ d ≤ 4*q^3 := by
  have hq' : q ≤ q^3 := Nat.le_self_pow (by decide) _
  rcases List.mem_cons.mp hd with hd | hd
  · omega
  have := Small.mem_factors.mp (Small.mem_interval.mp hd)
  omega

theorem mid_bounds (_hq : 2 ≤ q) (hc : c ∈ interval q) : 0 < c ∧ c ≤ 4*q^3 := by
  have hq' : q ≤ q^3 := Nat.le_self_pow (by decide) _
  have := Small.mem_factors.mp (Small.mem_interval.mp hc)
  omega

theorem last_pos (hq : 2 ≤ q) (hh : 0 < h) (hd : d ∈ ends q) :
    0 < last q h d := div_pos (height_pos hq hh) (by exact_mod_cast (end_bounds hq hd).1)

theorem pair_pos (hq : 2 ≤ q) (hh : 0 < h) (hd : d ∈ ends q) (hc : c ∈ interval q) :
    0 < pair q h d c := div_pos (last_pos hq hh hd) (by exact_mod_cast (mid_bounds hq hc).1)

theorem last_eq (hq : 2 ≤ q) (hd : d ∈ ends q) (h : ℚ) :
    (d:ℚ) * last q h d = height q h := by
  have := (end_bounds hq hd).1
  unfold last
  field_simp

theorem pair_eq (hq : 2 ≤ q) (hc : c ∈ interval q) (d : ℕ) (h : ℚ) :
    (c:ℚ) * pair q h d c = last q h d := by
  have := (mid_bounds hq hc).1
  unfold pair
  field_simp

end DSA.Box.Fine
