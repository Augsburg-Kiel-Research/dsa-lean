/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAM

@[expose] public section

/-!
# Bit costs of primitive operations

A signed word pays for its magnitude and a sign bit. Loads and stores
pay for the address as well as the data transferred. The nonlinear
arithmetic instructions pay an additional polylogarithmic factor.
The counter is independent of the external fuel bound.
-/
namespace DSA.RAM

variable {p : Program}

def charge (before after : State p) (cost : ℕ) : State p :=
  {after with time := before.time + cost}

def step (I : Input) (s : State p) : State p :=
  match s.status with
  | .halted => s
  | .fault => s
  | .running =>
    match p.code[s.pc]? with
    | none => charge s (fail s .instructionOutOfBounds) 1
    | some i => charge s (execute p I i s) (instructionCost I s i)

def run (I : Input) : ℕ → State p → State p
  | 0, s => s
  | n+1, s => run I n (step I s)

def runFor (p : Program) (I : Input) (fuel : ℕ) := run I fuel (initialState p)

theorem operands (op : IntOperation) (x y : ℤ) :
    bits x + bits y + bits (evaluateInt op x y) ≤ price op x y := by
  cases op <;> simp only [price] <;> try exact le_rfl
  all_goals exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem load_cost (I : Input) (s : State p) (dst a : Fin p.regs) :
    bits (s.intReg a) + bits (s.intMemory (s.intReg a).toNat) <
      instructionCost I s (.loadInt dst a) := by
  simp only [instructionCost,payload]
  omega

theorem store_cost (I : Input) (s : State p) (a b : Fin p.regs) :
    bits (s.intReg a) + bits (s.intReg b) < instructionCost I s (.storeInt a b) := by
  simp only [instructionCost,payload]
  omega

theorem step_running (I : Input) (s : State p) (h : s.status = .running) :
    s.time < (step I s).time := by
  simp only [step,h]
  split <;> simp [charge,instructionCost]

theorem step_absorbed (I : Input) (s : State p) (h : s.status ≠ .running) : step I s = s := by
  cases he : s.status <;> simp_all [step]

theorem step_time (I : Input) (s : State p) : s.time ≤ (step I s).time := by
  by_cases h : s.status = .running
  · exact (step_running I s h).le
  · rw [step_absorbed I s h]

theorem run_add (I : Input) (s : State p) (a b : ℕ) :
    run I (a+b) s = run I b (run I a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; exact ih (step I s)

theorem run_absorbed (I : Input) (s : State p) (h : s.status ≠ .running) (a : ℕ) :
    run I a s = s := by
  induction a with
  | zero => rfl
  | succ a ih => rw [run,step_absorbed I s h,ih]

theorem run_bound (I : Input) (s : State p) (a : ℕ)
    (h : (run I a s).status = .running) : s.time + a ≤ (run I a s).time := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    have hs : s.status = .running := by
      by_contra hn
      rw [run_absorbed I s hn] at h
      exact hn h
    rw [run] at h ⊢
    have := ih _ h
    have := step_running I s hs
    omega

end DSA.RAM
