/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMCompile

@[expose] public section

namespace DSA.RAM.Block

variable {p : Program} {I : Input} {pc u v m n : ℕ}

variable {k : ℕ}

def timeBound (b : Block k) (t : ℕ) := t * penalty b.program + 1

/-- No abstract invocation of a block is an extra machine instruction.
A run of the compiled fixed program, from the machine's zero state,
halts within the charged fuel with the required output. -/
theorem executes {b : Block k} {y : Frame k} (h : Exec I b {} y m) :
    let s := runFor b.program I (timeBound b m)
    s.status = .halted ∧ result s = y.out.reverse ∧ s.time ≤ timeBound b m := by
  have hp := compile (p := b.program) h (installed b)
  rw [zero_add] at hp
  obtain ⟨n,hs,ht⟩ := hp (initialState b.program) ⟨rfl,rfl,rfl⟩
  let s := runFor b.program I n
  change At s b.len y at hs
  change s.time ≤ 0 + m*penalty b.program at ht
  have hn : n ≤ s.time := by
    have := run_bound I (initialState b.program) n hs.1
    exact (Nat.le_add_left _ _).trans this
  have he : step I s = charge s (execute b.program I .halt s) 1 := by
    rw [step,hs.1,hs.2.1,terminator]
    rfl
  have hh : (step I s).status = .halted := by rw [he]; rfl
  have ho : result (step I s) = y.out.reverse := by
    rw [he,← hs.2.2]
    rfl
  have hc : (step I s).time ≤ timeBound b m := by
    rw [he]
    change s.time + 1 ≤ _
    unfold timeBound
    omega
  have hf : n+1 ≤ timeBound b m := by unfold timeBound; omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hf
  have hg : runFor b.program I (timeBound b m) = step I s := by
    rw [hr,runFor,run_add,run_add]
    exact run_absorbed I (step I s) (by simp [hh]) r
  dsimp only
  rw [hg]
  exact ⟨hh,ho,hc⟩

end DSA.RAM.Block
