/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMCompact
public import DSA.RAMCompare
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! Each output is a signed binary word stream. The witnesses below are
stopping times only. The instructions cannot read them. -/

variable {p : Program} {I : Input} {ys : List ℤ} {n t : ℕ}

def volume (xs : List ℤ) := (xs.map bits).sum

theorem volume_append (xs ys : List ℤ) : volume (xs ++ ys) = volume xs + volume ys := by
  simp [volume]

theorem volume_split (xs : List ℤ) (i : ℕ) :
    volume (xs.take i) + volume (xs.drop i) = volume xs := by
  rw [← volume_append,List.take_append_drop]

theorem volume_take (xs : List ℤ) (i : ℕ) : volume (xs.take i) ≤ volume xs :=
  (Nat.le_add_right ..).trans_eq (volume_split xs i)

theorem volume_drop (xs : List ℤ) (i : ℕ) : volume (xs.drop i) ≤ volume xs :=
  (Nat.le_add_left ..).trans_eq (volume_split xs i)

theorem words (xs : List ℤ) : xs.length ≤ volume xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change xs.length+1 ≤ bits x + volume xs
    unfold bits
    omega

theorem exec_volume (I : Input) (s : State p) (a : Instruction p.regs) :
    volume (execute p I a s).output ≤ volume s.output + instructionCost I s a := by
  cases a <;> simp only [execute]
  all_goals try split
  all_goals try exact Nat.le_add_right ..
  change _ ≤ volume s.output + (2*bits _+1)
  simp [volume];omega

theorem step_volume (I : Input) (s : State p) (h : volume s.output ≤ s.time) :
    volume (step I s).output ≤ (step I s).time := by
  unfold step
  split
  · exact h
  · exact h
  split
  · exact h.trans (Nat.le_succ _)
  rename_i a _
  exact (exec_volume I s a).trans (Nat.add_le_add_right h _)

theorem run_volume (I : Input) (s : State p) (h : volume s.output ≤ s.time) (k : ℕ) :
    volume (RAM.run I k s).output ≤ (RAM.run I k s).time := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (step_volume I s h)

def Call (p : Program) (I : Input) (ys : List ℤ) (t : ℕ) : Prop :=
  ∃ k, let s := runFor p I k
       s.status = .halted ∧ result s = ys ∧ s.time = t

theorem Call.of_run {k : ℕ} (h : (runFor p I k).status = .halted) :
    Call p I (result (runFor p I k)) (runFor p I k).time :=
  ⟨k,h,rfl,rfl⟩

theorem Call.volume (h : Call p I ys t) : Pipeline.volume ys ≤ t := by
  obtain ⟨k,_,rfl,rfl⟩ := h
  have hh := run_volume I (initialState p) (Nat.le_refl _) k
  change Pipeline.volume (runFor p I k).output ≤ (runFor p I k).time at hh
  simpa [result,Pipeline.volume] using hh

theorem Call.length (h : Call p I ys t) : ys.length ≤ t := (words ys).trans h.volume

theorem Call.deterministic {zs : List ℤ} {u : ℕ}
    (h : Call p I ys t) (g : Call p I zs u) : ys = zs ∧ t = u := by
  obtain ⟨k,hk,rfl,rfl⟩ := h
  obtain ⟨l,hl,rfl,rfl⟩ := g
  have same {a b : ℕ} (ha : (runFor p I a).status = .halted) (hab : a ≤ b) :
      runFor p I a = runFor p I b := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    unfold runFor
    rw [run_add,run_absorbed I (RAM.run I a (initialState p)) (by change (runFor p I a).status ≠ _;rw [ha];decide) c]
  have he : runFor p I k = runFor p I l :=
    (le_total k l).elim (same hk) (fun h => (same hl h).symm)
  rw [he];exact ⟨rfl,rfl⟩

end DSA.RAM.Peak.Pipeline
