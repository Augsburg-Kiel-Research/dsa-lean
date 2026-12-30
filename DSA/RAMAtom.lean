/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMPath

@[expose] public section

namespace DSA.RAM.Block

variable {p : Program} {I : Input} {pc u v m n : ℕ}

namespace Path

variable {x : Frame p.regs}

theorem atom_step {i : Instruction p.regs} (hi : primitive i = true)
    (ok : (effect I x i).status = .running) {s : State p} (hs : At s pc x) :
    At (execute p I i s) (pc+1) (readFrame (p := blank p.regs) (effect I x i)) ∧
      (execute p I i s).time = s.time ∧
      instructionCost I s i = instructionCost I x.state i := by
  obtain ⟨hl,rfl,rfl⟩ := hs
  cases i <;>
    simp [At,effect,Frame.state,primitive,execute,readFrame,instructionCost,payload,hl,
      setInt,fail,blank] at hi ok ⊢
  all_goals try (split_ifs at *; simp_all)
  all_goals try split at ok <;> simp_all
  all_goals rfl

theorem atom {i : Instruction p.regs} (hi : primitive i = true)
    (ok : (effect I x i).status = .running) (hc : p.code[pc]? = some i) :
    Path p I pc x (pc+1) (readFrame (p := blank p.regs) (effect I x i)) (instructionCost I x.state i) := by
  apply single hc
  intro s hs
  obtain ⟨ha,_,he⟩ := atom_step hi ok hs
  exact ⟨ha,he.le.trans (Nat.le_mul_of_pos_right _ (by unfold penalty; omega))⟩

end Path
end DSA.RAM.Block
