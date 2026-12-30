/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMPrior

@[expose] public section

/-!
# Charging each actual comparison to the two consecutive real labels

The charge for a preceding label is carried past any number of dummy
entries. The potential telescopes, so no key contributes more than twice.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

def traffic (v : Key) (x : Table) (n i : ℕ) :=
  if x i < n then charge v (labels x n i) + weight v (x i) else 0

theorem traffic_next (v : Key) (x : Table) (n i : ℕ) :
    traffic v x n i + charge v (labels x n (i+1)) ≤
      charge v (labels x n i) + 2*weight v (x i) := by
  rw [labels_succ,traffic]
  by_cases h : x i < n
  · simp [h,charge,prev_append]; omega
  · rw [ite_eq_right h,ite_eq_right h]
    omega

theorem traffic_sum (v : Key) (x : Table) (n N : ℕ) :
    (∑ i ∈ range N, traffic v x n i) + charge v (labels x n N) ≤ 2*volume v x N := by
  induction N with
  | zero => simp [labels_zero,charge,volume]
  | succ N ih =>
    rw [sum_range_succ,add_assoc]
    unfold volume at ih ⊢
    rw [sum_range_succ]
    have := traffic_next v x n N
    omega

theorem traffic_bound (hi : i < N) : traffic v x n i ≤ 2*volume v x N :=
  (single_le_sum (f := traffic v x n) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans
    ((Nat.le_add_right _ _).trans (traffic_sum _ _ _ _))

def stepCost (N L c : ℕ) := 64*(cap N+1) + bill N L c + 2*c
def expense (N L : ℕ) :=
  (N+1)*(2*cap N+2) + N*(64*(cap N+1)) +
  (N*(32*(cap N+1)) + 16*L) * logCost N (2*L) + 4*L + 10*(cap N+1)

theorem step_sum (v : Key) (x : Table) (n N : ℕ) :
    let V := volume v x N
    10*(cap N+1) + ((N+1)*(2*cap N+1+1) +
      ∑ i ∈ range N, stepCost N (2*V) (traffic v x n i)) ≤ expense N V := by
  dsimp only
  have hh : ∑ i ∈ range N, traffic v x n i ≤ 2*volume v x N :=
    (Nat.le_add_right _ _).trans (traffic_sum _ _ _ _)
  have hl := Nat.mul_le_mul_right (logCost N (2*volume v x N)) hh
  simp only [expense,stepCost,bill,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  linarith

theorem expense_bound (N L : ℕ) :
    expense N L ≤ (128*(N+1)*(cap N+1) + 24*L)*logCost N (2*L) := by
  have h := Nat.le_mul_of_pos_right (96*(N+1)*(cap N+1)+8*L) (log_pos N (2*L))
  have hh := Nat.zero_le ((cap N+1)*logCost N (2*L))
  unfold expense
  linarith [Nat.zero_le (N*cap N),Nat.zero_le N,Nat.zero_le (cap N),Nat.zero_le L]

end DSA.RAM.Sorting.Ranks
