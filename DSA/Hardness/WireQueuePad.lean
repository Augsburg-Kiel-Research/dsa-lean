/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeFast
public import DSA.Hardness.WireEncoding

@[expose] public section

namespace DSA.Hardness.Wire.QueueSearch
open Machine Turing.MultiTapeTM ComputableInPolyTime

/-! Each tested width receives the same original instance and accuracy.
The Boolean test reads the restored packing on the original instance. -/

variable (N : ℕ → ℕ) (call : Query → ℕ → Tape) (ok : Query → Tape → Bool)

def sweep (x : Query) : Bool :=
  (List.range (N x.1)).any fun i => ok x (Batch.Fast.machine (call x (i+1)))

theorem sweep_iff (x : Query) :
    sweep N call ok x = true ↔
      ∃ M, 0 < M ∧ M ≤ N x.1 ∧ ok x (Batch.Fast.machine (call x M)) = true := by
  simp only [sweep,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i+1,Nat.succ_pos _,hi,h⟩
  · rintro ⟨_|i,hi,hb,h⟩
    · exact (Nat.not_lt_zero _ hi).elim
    · exact ⟨i,hb,h⟩

end DSA.Hardness.Wire.QueueSearch
