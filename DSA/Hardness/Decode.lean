/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Ranks
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace DSA.Hardness.Decode
open Ranks

/-!
# Recovering a matching from the room tests

There are four initial checkpoints of full total load and `k` further
checkpoints of full request count. A loss at an initial checkpoint costs
at least one unit of slack. Later losses are measured in whole requests.
The outside already has to accommodate the requests of the missing rooms.
-/

/-- The requests occupying one region at a late checkpoint. -/
structure Batch (U : ℕ) where
  count : ℕ
  height : Fin count → ℕ
  lower : ∀ i, U - 1 ≤ height i

def Batch.load {U : ℕ} (a : Batch U) := ∑ i, a.height i

theorem Batch.load_lower {U : ℕ} (a : Batch U) : a.count * (U-1) ≤ a.load := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a.lower i)
  simpa [Batch.load] using h

/-- Checkpoint data after identifying the exact rooms. The outside
includes all other gaps, including those shorter than a room. -/
structure Slots (m R D U k : ℕ) (Room : Type*) [Fintype Room] where
  rooms : Fintype.card Room + R = m
  initial : Fin 4 → Room → ℕ
  init_fit : ∀ t r, initial t r ≤ 4 * U
  init_outside : Fin 4 → ℕ
  init_out_fit : ∀ t, init_outside t ≤ 4 * R * U + D
  init_active : ∀ t, (∑ r, initial t r) + init_outside t = m * (4 * U)
  inside : Fin k → Room → Batch U
  outside : Fin k → Batch U
  in_fit : ∀ t r, (inside t r).load ≤ 4 * U
  out_fit : ∀ t, (outside t).load ≤ 4 * R * U + D
  active : ∀ t, (∑ r, (inside t r).count) + (outside t).count = 4 * m

variable {m R D U k L q : ℕ} {Room : Type*} [Fintype Room]

namespace Slots
variable (a : Slots m R D U k Room)

/-- At each of the initial checkpoints full total load leaves at most
`D` units of unused capacity inside the rooms. -/
theorem init_slack (t : Fin 4) : (∑ r, (4 * U - a.initial t r)) ≤ D := by
  have hsum : (∑ r, a.initial t r) + (∑ r, (4 * U - a.initial t r)) =
      Fintype.card Room * (4 * U) := by
    rw [← sum_add_distrib, ← card_univ]
    exact sum_const_nat (fun r _ => Nat.add_sub_of_le (a.init_fit t r))
  have hrooms := congrArg (fun x => x * (4 * U)) a.rooms
  change (Fintype.card Room + R) * (4 * U) = m * (4 * U) at hrooms
  rw [Nat.add_mul, ← Nat.mul_assoc R 4, Nat.mul_comm R 4] at hrooms
  have := a.init_out_fit t
  have := a.init_active t
  omega

/-- No room can hold five requests. -/
theorem at_most_four (hU : 6 ≤ U) (t : Fin k) (r : Room) :
    (a.inside t r).count ≤ 4 := by
  have h := (a.inside t r).load_lower.trans (a.in_fit t r)
  by_contra! h5
  have := (Nat.mul_le_mul_right (U-1) h5).trans h
  omega

/-- Missing places, summed over all rooms at one late checkpoint.
The term `4 * R * U` cancels against the compulsory outside requests. -/
theorem missing_at (hU : 6 ≤ U) (t : Fin k) :
    (∑ r, (4 - (a.inside t r).count)) * (U-1) ≤ 4 * R + D := by
  have hsum : (∑ r, (a.inside t r).count) + (∑ r, (4 - (a.inside t r).count)) =
      Fintype.card Room * 4 := by
    rw [← sum_add_distrib, ← card_univ]
    exact sum_const_nat (fun r _ => Nat.add_sub_of_le (a.at_most_four hU t r))
  have he : (a.outside t).count = 4 * R + (∑ r, (4 - (a.inside t r).count)) := by
    have := a.rooms
    have := a.active t
    omega
  have h := (a.outside t).load_lower.trans (a.out_fit t)
  rw [he, Nat.add_mul, Nat.mul_sub, Nat.mul_one] at h
  omega

/-- Total unused height at the first four checkpoints of one room. -/
def slack (r : Room) := ∑ t, (4 * U - a.initial t r)

/-- Total number of absent requests at the subsequent checkpoints. -/
def missing (r : Room) := ∑ t, (4 - (a.inside t r).count)

def regular := univ.filter (fun r => a.slack r + a.missing r = 0)

theorem mem_regular (hU : 6 ≤ U) (r : Room) :
    r ∈ a.regular ↔ (∀ t, a.initial t r = 4 * U) ∧ (∀ t, (a.inside t r).count = 4) := by
  rw [regular, mem_filter, and_iff_right (mem_univ _), Nat.add_eq_zero_iff, slack, missing,
    sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ, forall_true_left]
  refine and_congr (forall_congr' fun t => ?_) (forall_congr' fun t => ?_)
  · have := a.init_fit t r
    omega
  · have := a.at_most_four hU t r
    omega

theorem total_slack : (∑ r, a.slack r) ≤ 4 * D := by
  unfold slack
  rw [sum_comm]
  exact (sum_le_sum (fun t _ => a.init_slack t)).trans (by simp)

theorem total_missing (hU : 6 ≤ U) :
    (∑ r, a.missing r) * (U-1) ≤ k * (4 * R + D) := by
  unfold missing
  rw [sum_comm, sum_mul]
  exact (sum_le_sum (fun t _ => a.missing_at hU t)).trans (by simp)

/-- Counting a room repeatedly if it fails several tests only increases
the upper bound on the number of irregular rooms. -/
theorem count :
    m ≤ a.regular.card + R + 4 * D + ∑ r, a.missing r := by
  let p := fun r => a.slack r + a.missing r = 0
  have hpart : a.regular.card + (univ.filter (fun r => ¬ p r)).card = Fintype.card Room :=
    (card_filter_add_card_filter_not (s := univ) p).trans card_univ
  have hbad : (univ.filter (fun r => ¬ p r)).card ≤ ∑ r, (a.slack r + a.missing r) := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum (fun r _ => ?_)
    unfold p
    split <;> omega
  rw [sum_add_distrib] at hbad
  have := a.total_slack
  have := a.rooms
  omega

/-- For the logarithmic gap construction three units of excess per
unit of strip slack suffice for all later checkpoints together. -/
theorem late_bound (hL : 0 < L) (hk : k ≤ 64 * L)
    (hU : U = 210 * L) (hR : R ≤ 2 * D) :
    (∑ r, a.missing r) ≤ 3 * D := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 209 * L by omega)
  calc
    _ ≤ (∑ r, a.missing r) * (U-1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ k * (4 * R + D) := a.total_missing (by omega)
    _ ≤ 64 * L * (9 * D) := Nat.mul_le_mul hk (by omega)
    _ = 576 * (L * D) := by ring
    _ ≤ 627 * (L * D) := by omega
    _ = 3 * D * (209 * L) := by ring

/-- All losses including the absent rooms and the four initial tests. -/
theorem regular_count (hL : 0 < L) (hk : k ≤ 64 * L)
    (hU : U = 210 * L) (hR : R ≤ 2 * D) :
    m ≤ a.regular.card + 9 * D := by
  have := a.late_bound hL hk hU hR
  have := a.count
  omega

/-- Conditional decoder. The data about ranks and comparisons are needed
only on the regular rooms defined by the checkpoint loads and counts. -/
theorem decode (hL : 0 < L) (hk : k ≤ 64 * L) (hU : U = 210 * L) (hR : R ≤ 2 * D)
    {v w : Fin 3 → Fin m → Fin q}
    {i : ↥a.regular → Fin m} {s : Fin 3 → ↥a.regular → Fin m}
    (hq : q ≤ m) (hwidth : m ≤ 2 ^ L)
    (hi : Function.Injective i) (hs : ∀ g, Function.Injective (s g))
    (hw : ∀ g p, p.val < q → (w g p).val = p.val)
    (hvw : ∀ g r j, j < L →
      digit (v g (i r)).val (L - (j+1)) ≤ digit (w g (s g r)).val (L - (j+1)))
    (hwv : ∀ g r j, j < L →
      digit (w g (s g r)).val (L - (j+1)) ≤ digit (v g (i r)).val (L - (j+1)))
    (hplus : ∀ r, Monotone (fun g => classCode q (s g r).val))
    (hminus : ∀ r, Antitone (fun g => classCode q (s g r).val)) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + 9 * D := by
  obtain ⟨_, M, hM, hsize⟩ :=
    extract_of_tests (v := v) (w := w) hq hwidth hi hs hw hvw hwv hplus hminus
  refine ⟨M, hM, ?_⟩
  rw [Fintype.card_coe] at hsize
  have := a.regular_count hL hk hU hR
  omega

end Slots
end DSA.Hardness.Decode
