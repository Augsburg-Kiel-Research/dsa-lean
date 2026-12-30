/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMScanStep

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

open Finset
variable {x y : Table} {h d : ℕ}

def mate (h d i : ℕ) :=
  if Left h d i then i+d else if d ≤ i ∧ Left h d (i-d) then i-d else i

theorem mate_left (hi : Left h d i) : mate h d i = i+d := by
  rw [mate,ite_eq_left hi]

theorem mate_right (hd : 0 < d) (hi : Left h d i) : mate h d (i+d) = i := by
  rw [mate,ite_eq_right (hi.next hd),ite_eq_left ⟨by omega,by simpa using hi⟩,Nat.add_sub_cancel]

theorem mate_involution (h : ℕ) (hd : 0 < d) : Function.Involutive (mate h d) := by
  intro i
  by_cases hi : Left h d i
  · rw [mate_left hi,mate_right hd hi]
  by_cases hj : d ≤ i ∧ Left h d (i-d)
  · have he := mate_right hd hj.2
    rw [Nat.sub_add_cancel hj.1] at he
    rw [he,mate_left hj.2,Nat.sub_add_cancel hj.1]
  · have he : mate h d i = i := by rw [mate,ite_eq_right hi,ite_eq_right hj]
    rw [he,he]

theorem mate_lt (hi : i < n) (hd : 0 < d) (hs : 2*h ∣ n) : mate h d i < n := by
  unfold mate
  split
  · rename_i hl
    exact hl.bound hd hs hi
  split <;> omega

theorem stage_sum (hy : Stage v n h d x y) (hd : 0 < d) (hi : i < n) :
    weight v (y i) + weight v (y (mate h d i)) =
    weight v (x i) + weight v (x (mate h d i)) := by
  have pair_sum {j} (hj : j < n) (hl : Left h d j) :
      weight v (y j) + weight v (y (j+d)) = weight v (x j) + weight v (x (j+d)) := by
    have hp : (y j,y (j+d)) = chosen v h d (x j) (x (j+d)) := hy.1 j hj hl
    rcases chosen_pair v h d (x j) (x (j+d)) with he|he <;>
      rw [he] at hp <;> rw [(Prod.mk.inj hp).1,(Prod.mk.inj hp).2]
    omega
  by_cases hl : Left h d i
  · rw [mate_left hl]
    exact pair_sum hi hl
  by_cases hr : d ≤ i ∧ Left h d (i-d)
  · have he := mate_right hd hr.2
    have hp := pair_sum (by omega) hr.2
    rw [Nat.sub_add_cancel hr.1] at he hp
    rw [he]
    omega
  · have he : mate h d i = i := by rw [mate,ite_eq_right hl,ite_eq_right hr]
    rw [he,hy.2 i hi hl (by rintro j rfl hj;exact hr ⟨by omega,by simpa using hj⟩)]

theorem stage_volume (hy : Stage v n h d x y) (hd : 0 < d) (hs : 2*h ∣ n) :
    volume v y n = volume v x n := by
  have eq (z : Table) :
      ∑ i ∈ range n, weight v (z (mate h d i)) = volume v z n := by
    have hh := mate_involution h hd
    exact sum_bij' (fun i _ => mate h d i) (fun i _ => mate h d i)
      (fun _ hi => mem_range.mpr (mate_lt (mem_range.mp hi) hd hs))
      (fun _ hi => mem_range.mpr (mate_lt (mem_range.mp hi) hd hs))
      (fun i _ => hh i) (fun i _ => hh i) (fun _ _ => rfl)
  have he := sum_congr (s₁ := range n) rfl (fun i hi => stage_sum hy hd (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,eq,eq] at he
  unfold volume at *
  omega

end DSA.RAM.Sorting
