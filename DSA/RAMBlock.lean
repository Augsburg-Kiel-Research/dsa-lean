/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMCost

@[expose] public section

/-! Structured binary RAM programs. Jump targets are determined by
the compiler. A primitive command may inspect neither the code nor
the time. The execution relation accounts for data costs and for
each control transfer. Compilation pays the extra bits of actual
jump targets, a constant for each fixed source program. -/

namespace DSA.RAM

structure Frame (k : ℕ) where
  reg : Fin k → ℤ := fun _ => 0
  mem : ℕ → ℤ := fun _ => 0
  out : List ℤ := []

structure Test (k : ℕ) where
  op : Comparison
  a : Fin k
  b : Fin k

variable {k : ℕ}

def Test.eval (t : Test k) (s : Frame k) := compareInt t.op (s.reg t.a) (s.reg t.b)
def Test.cost (t : Test k) (s : Frame k) := bits (s.reg t.a) + bits (s.reg t.b) + 1

def primitive : Instruction k → Bool
  | .branchInt .. | .jump .. | .halt => false
  | _ => true

def blank (k : ℕ) : Program := ⟨k,#[]⟩

def Frame.state (s : Frame k) : State (blank k) :=
  {intReg := s.reg, intMemory := s.mem, output := s.out}

def readFrame {p : Program} (s : State p) : Frame p.regs := ⟨s.intReg,s.intMemory,s.output⟩

def effect (I : Input) (s : Frame k) (i : Instruction k) := execute (blank k) I i s.state

inductive Block (k : ℕ) where
  | skip
  | atom (i : Instruction k)
  | seq (a b : Block k)
  | cond (t : Test k) (a b : Block k)
  | loop (t : Test k) (body : Block k)

namespace Block

def len : Block k → ℕ
  | .skip => 0
  | .atom _ => 1
  | .seq a b => a.len + b.len
  | .cond _ a b => 1+a.len+1+b.len
  | .loop _ a => 1+a.len+1

def code (pc : ℕ) : Block k → List (Instruction k)
  | .skip => []
  | .atom i => [i]
  | .seq a b => a.code pc ++ b.code (pc+a.len)
  | .cond t a b =>
    .branchInt t.op t.a t.b (pc+1) (pc+1+a.len+1) ::
      (a.code (pc+1) ++ [.jump (pc+1+a.len+1+b.len)] ++ b.code (pc+1+a.len+1))
  | .loop t a =>
    .branchInt t.op t.a t.b (pc+1) (pc+1+a.len+1) :: (a.code (pc+1) ++ [.jump pc])

def program (b : Block k) : Program := ⟨k,(b.code 0 ++ [Instruction.halt]).toArray⟩

theorem code_len (b : Block k) (pc : ℕ) : (b.code pc).length = b.len := by
  induction b generalizing pc <;> simp [code,len, *] <;> omega

inductive Exec (I : Input) : Block k → Frame k → Frame k → ℕ → Prop where
  | skip (s) : Exec I .skip s s 0
  | atom {i : Instruction k} {s : Frame k} (h : primitive i = true)
      (ok : (effect I s i).status = .running) :
      Exec I (.atom i) s (readFrame (effect I s i)) (instructionCost I s.state i)
  | seq {a b s u v m n} (ha : Exec I a s u m) (hb : Exec I b u v n) :
      Exec I (.seq a b) s v (m+n)
  | yes {t : Test k} {a b s u m} (ht : t.eval s = true) (ha : Exec I a s u m) :
      Exec I (.cond t a b) s u (t.cost s + m + 1)
  | no {t : Test k} {a b s u n} (ht : t.eval s = false) (hb : Exec I b s u n) :
      Exec I (.cond t a b) s u (t.cost s + n)
  | done {t : Test k} {a s} (ht : t.eval s = false) :
      Exec I (.loop t a) s s (t.cost s)
  | more {t : Test k} {a s u v m n} (ht : t.eval s = true)
      (ha : Exec I a s u m) (hb : Exec I (.loop t a) u v n) :
      Exec I (.loop t a) s v (t.cost s + m + 1 + n)
  | weaken {a s u m n} (ha : Exec I a s u m) (h : m ≤ n) : Exec I a s u n

end Block
end DSA.RAM
