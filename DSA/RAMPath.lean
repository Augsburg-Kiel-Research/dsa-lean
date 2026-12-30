/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLayout

@[expose] public section

namespace DSA.RAM.Block

variable {p : Program} {I : Input} {pc u v m n : ℕ}

def At (s : State p) (pc : ℕ) (x : Frame p.regs) :=
  s.status = .running ∧ s.pc = pc ∧ readFrame s = x

def Path (p : Program) (I : Input) (pc : ℕ) (x : Frame p.regs)
    (u : ℕ) (y : Frame p.regs) (m : ℕ) :=
  ∀ s : State p, At s pc x → ∃ n : ℕ, At (run I n s) u y ∧
    (run I n s).time ≤ s.time + m*penalty p

namespace Path
variable {x y z : Frame p.regs}

theorem refl : Path p I pc x pc x 0 :=
  fun _ hs => ⟨0,hs,by simp [run]⟩

theorem trans (h : Path p I pc x u y m) (g : Path p I u y v z n) :
    Path p I pc x v z (m+n) := by
  intro s hs
  obtain ⟨a,ha,ta⟩ := h s hs
  obtain ⟨b,hb,tb⟩ := g _ ha
  refine ⟨a+b,?_⟩
  rw [run_add,Nat.add_mul]
  exact ⟨hb,by omega⟩

theorem weaken (h : Path p I pc x u y m) (hm : m ≤ n) : Path p I pc x u y n := by
  intro s hs
  obtain ⟨a,ha,ta⟩ := h s hs
  exact ⟨a,ha,ta.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)⟩

theorem single {i : Instruction p.regs} (hc : p.code[pc]? = some i)
    (h : ∀ s : State p, At s pc x → At (execute p I i s) u y ∧
      instructionCost I s i ≤ m * penalty p) :
    Path p I pc x u y m := by
  intro s hs
  obtain ⟨ha,hm⟩ := h s hs
  refine ⟨1,?_⟩
  simp only [run,step,hs.1,hs.2.1,hc]
  exact ⟨ha,Nat.add_le_add le_rfl hm⟩

theorem jump (hc : p.code[pc]? = some (.jump u)) (hu : u ≤ p.code.size) :
    Path p I pc x u x 1 := by
  apply single hc
  intro s hs
  refine ⟨⟨hs.1,rfl,hs.2.2⟩,?_⟩
  have := label_bits hu
  simp only [instructionCost,payload,penalty,one_mul]
  omega

theorem branch (t : Test p.regs)
    (hc : p.code[pc]? = some (.branchInt t.op t.a t.b u v))
    (hu : u ≤ p.code.size) (hv : v ≤ p.code.size) :
    Path p I pc x (if t.eval x then u else v) x (t.cost x) := by
  apply single hc
  rintro s ⟨hs,_,rfl⟩
  refine ⟨⟨hs,rfl,rfl⟩,?_⟩
  have := label_bits hu
  have := label_bits hv
  simp only [instructionCost,payload,penalty,Test.cost,readFrame,mul_add,add_mul,mul_one,one_mul]
  omega

end Path
end DSA.RAM.Block
