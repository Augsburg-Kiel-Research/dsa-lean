/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMStageMass

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

open Finset
variable {x : Table} {h d : ℕ}

theorem shift_sum (v : Key) (x : Table) (n d : ℕ) :
    ∑ i ∈ range n, item v x n (i+d) ≤ volume v x n := by
  let f := fun i => i+d
  have hf : Set.InjOn f (range n : Set ℕ) := by
    intro i _ j _ he
    exact Nat.add_right_cancel he
  change ∑ i ∈ range n, item v x n (f i) ≤ _
  rw [← sum_image hf]
  have he : volume v x n = ∑ i ∈ range n, item v x n i := by
    exact sum_congr rfl fun _ hi => (ite_eq_left (mem_range.mp hi)).symm
  rw [he]
  have hg (i : ℕ) (hi : i ∉ range n) : item v x n i = 0 := by
    simp [item,mt mem_range.mpr hi]
  have hs : ∑ i ∈ range n, item v x n i =
      ∑ i ∈ range n ∪ (range n).image f, item v x n i :=
    sum_subset subset_union_left (fun i _ h => hg i h)
  rw [hs]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (by intros;omega)

def fixed (n L : ℕ) :=
  selectCost n (2*L) + (swapCost n (2*L) 0 + 6*(cap n+1)) + (3*cap n+1)
def rate (n L : ℕ) := 8*logCost n (2*L)+2

theorem stepCost_eq (v : Key) (x : Table) (n L d a : ℕ) :
    stepCost v x n L d a = fixed n L + rate n L*(item v x n a + item v x n (a+d)) := by
  unfold stepCost fixed swapCost bill rate
  ring

def scanCost (n L : ℕ) :=
  (n+1)*(2*cap n + 2) + (n*fixed n L + rate n L*(2*L))

theorem sum_cost (q : Valid v x n L h d) :
    (n+1)*(2*cap n+1+1) + ∑ a ∈ range n, stepCost v x n L d a ≤ scanCost n L := by
  have he : ∑ i ∈ range n, item v x n i = volume v x n :=
    sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)
  simp only [stepCost_eq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,he,scanCost]
  have hh := Nat.add_le_add q.total ((shift_sum v x n d).trans q.total)
  rw [← two_mul] at hh
  exact Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hh))

end DSA.RAM.Sorting
