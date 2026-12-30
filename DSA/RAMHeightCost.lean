/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMHeights

@[expose] public section

namespace DSA.RAM.Round

open Finset

variable {n d : ℕ} (X : Instance (Fin n))

def total (d : ℕ) := volume X + n*(2*width X d + 1)

theorem sum_work (hd : 0 < d) : ∑ i, work X d i ≤ total X d := by
  refine (sum_le_sum (s := univ) (fun i _ => work_le X i hd)).trans ?_
  simp [sum_add_distrib,volume,total]

theorem sum_time (hd : 0 < d) :
    ∑ i, (runHeight X d i).time ≤ chargeBound (total X d) := by
  calc
    _ ≤ ∑ i, 100*work X d i*((3*total X d).log2+1)^2 := by
      apply sum_le_sum
      intro i hi
      have hw : work X d i ≤ total X d :=
        (single_le_sum (f := work X d) (fun _ _ => Nat.zero_le _) hi).trans (sum_work X hd)
      have hn : 3*work X d i ≠ 0 := by unfold work budget; omega
      have hl := Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr
        ((Nat.mul_le_mul_left 3 hw).trans_lt Nat.lt_log2_self))
      exact (run_height X d i).2.2.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,chargeBound]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_work X hd))

theorem all_heights (hd : 0 < d) :
    (∀ i, (runHeight X d i).status = .halted ∧
      result (runHeight X d i) = [↑(Near.size X d i)]) ∧
      ∑ i, (runHeight X d i).time ≤ chargeBound (total X d) :=
  ⟨fun i => ⟨(run_height X d i).1,(run_height X d i).2.1⟩,sum_time X hd⟩

end DSA.RAM.Round
