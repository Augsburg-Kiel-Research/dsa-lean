/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMCost
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace DSA.RAM.Exact

/-! The bit counter also bounds the total storage for the address
and value of each touched memory cell, including unused zero words.
This invariant holds after every instruction, not only at halt. -/

open Finset
variable {p : Program}

def footprint (s : State p) := ∑ i ∈ s.touchedInt, (bits i + bits (s.intMemory i))

theorem mem_step (s : State p) (a : ℕ) (g : ℕ → ℤ)
    (h : ∀ i, i ≠ a → g i = s.intMemory i) :
    (∑ i ∈ insert a s.touchedInt, (bits i + bits (g i))) ≤
      footprint s + (bits a + bits (g a)) := by
  rw [← sum_erase_add _ _ (mem_insert_self _ _),erase_insert_eq_erase]
  apply Nat.add_le_add_right
  have he : (∑ i ∈ s.touchedInt.erase a, (bits i + bits (g i))) =
      ∑ i ∈ s.touchedInt.erase a, (bits i + bits (s.intMemory i)) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [h _ (mem_erase.mp hi).1]
  rw [he]
  exact sum_le_sum_of_subset (erase_subset _ _)

theorem action (I : Input) (s : State p) (i : Instruction p.regs) :
    footprint (execute p I i s) ≤ footprint s + instructionCost I s i := by
  cases i with
  | loadInt d a =>
    by_cases h : 0 ≤ s.intReg a
    · have h' := mem_step s (s.intReg a).toNat s.intMemory (fun _ _ => rfl)
      have hc : bits ((s.intReg a).toNat) = bits (s.intReg a) := by
        rw [Int.toNat_of_nonneg h]
      rw [hc] at h'
      simp only [execute,addressOf,h,↓reduceIte,setInt,footprint,instructionCost,payload]
      unfold footprint at h'
      omega
    · simp [execute,addressOf,h,fail,footprint]
  | storeInt a r =>
    by_cases h : 0 ≤ s.intReg a
    · have h' := mem_step s (s.intReg a).toNat (Function.update s.intMemory
        (s.intReg a).toNat (s.intReg r)) (fun _ hi => Function.update_of_ne hi ..)
      have hc : bits ((s.intReg a).toNat) = bits (s.intReg a) := by
        rw [Int.toNat_of_nonneg h]
      rw [hc,Function.update_self] at h'
      simp only [execute,addressOf,h,↓reduceIte,footprint,instructionCost,payload]
      unfold footprint at h'
      omega
    · simp [execute,addressOf,h,fail,footprint]
  | intBinary _ _ _ _ | inputWord _ _ =>
    simp only [execute]
    split <;> simp [footprint,fail,setInt]
  | _ => simp [execute,setInt,footprint]

theorem invariant (I : Input) (s : State p) (h : footprint s ≤ s.time) :
    footprint (step I s) ≤ (step I s).time := by
  unfold step
  split
  · exact h
  · exact h
  · split
    · simpa [footprint,fail,charge] using h.trans (Nat.le_succ _)
    · exact (action _ _ _).trans (Nat.add_le_add_right h _)

theorem space (p : Program) (I : Input) (n : ℕ) :
    footprint (runFor p I n) ≤ (runFor p I n).time := by
  induction n with
  | zero => simp [runFor,RAM.run,footprint,initialState]
  | succ n ih =>
    rw [runFor,run_add]
    exact invariant _ _ ih

theorem prefix_space (p : Program) (I : Input) {i t : ℕ} (hi : i ≤ t) :
    footprint (runFor p I i) ≤ (runFor p I t).time := by
  apply (space _ _ _).trans
  induction hi with
  | refl => exact le_rfl
  | step h ih => rw [runFor,runFor,Nat.succ_eq_add_one,run_add];exact ih.trans (step_time _ _)

end DSA.RAM.Exact
