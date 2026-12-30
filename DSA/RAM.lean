/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Deterministic binary random access machine

The array of instructions and the register count are fixed before
the input. Source registers are read before any destination write.
A program can neither inspect its fuel nor read the cost counter.
The input and output words are signed binary integers.
-/
namespace DSA.RAM

inductive IntOperation where
  | add | sub | mul | div | mod | shl
  deriving DecidableEq, Repr


inductive Comparison where
  | equal | less | lessEqual
  deriving DecidableEq, Repr


/-- Fixed-register instructions. Division and remainder use Euclidean
division. A zero divisor causes a fault. A left shift appends the specified
number of zeros. A negative shift count is treated as zero. -/
inductive Instruction (k : ℕ) where
  | intConst (dst : Fin k) (value : ℤ)
  | intMove (dst src : Fin k)
  | intBinary (op : IntOperation) (dst left right : Fin k)
  | bitLength (dst src : Fin k)
  | inputSize (dst : Fin k)
  | inputWord (dst label : Fin k)
  | loadInt (dst address : Fin k)
  | storeInt (address src : Fin k)
  | jump (target : ℕ)
  | branchInt (op : Comparison) (left right : Fin k) (yes no : ℕ)
  | emit (src : Fin k)
  | halt

structure Program where
  regs : ℕ
  code : Array (Instruction regs)

/-- Termination and failure are distinct absorbing statuses. -/
inductive Status where
  | running | halted | fault
  deriving DecidableEq, Repr


inductive FaultReason where
  | instructionOutOfBounds
  | negativeAddress
  | zeroDivisor
  | inputLabelOutOfBounds
  deriving DecidableEq, Repr

structure State (p : Program) where
  pc : ℕ := 0
  intReg : Fin p.regs → ℤ := fun _ => 0
  intMemory : ℕ → ℤ := fun _ => 0
  touchedInt : Finset ℕ := ∅
  output : List ℤ := []
  status : Status := .running
  faultReason : Option FaultReason := none
  time : ℕ := 0


abbrev Input := Array ℤ

def initialState (p : Program) : State p := {}

/-- A negative integer does not denote a valid RAM address. -/
def addressOf (z : ℤ) : Option ℕ :=
  if 0 ≤ z then some z.toNat else none

def compareInt (op : Comparison) (x y : ℤ) : Bool :=
  match op with
  | .equal => decide (x = y)
  | .less => decide (x < y)
  | .lessEqual => decide (x ≤ y)

def evaluateInt (op : IntOperation) (x y : ℤ) : ℤ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .shl => x * 2 ^ y.toNat

def fail {p : Program} (s : State p) (why : FaultReason) : State p :=
  { s with status := .fault, faultReason := some why }

def setInt {p : Program} (s : State p) (dst : Fin p.regs) (x : ℤ) :
    State p :=
  { s with intReg := Function.update s.intReg dst x }


/-- Reading an invalid address faults, even if the destination
aliases its source. Memory is zero outside the stored addresses. -/
def execute (p : Program) (I : Input) (i : Instruction p.regs) (s : State p) : State p :=
  let next : State p := { s with pc := s.pc + 1 }
  match i with
  | .intConst dst value => setInt next dst value
  | .intMove dst src => setInt next dst (s.intReg src)
  | .intBinary op dst left right =>
      if (op = .div ∨ op = .mod) ∧ s.intReg right = 0 then fail next .zeroDivisor
      else setInt next dst (evaluateInt op (s.intReg left) (s.intReg right))
  | .bitLength dst src => setInt next dst (s.intReg src).natAbs.size
  | .inputSize dst => setInt next dst I.size
  | .inputWord dst label =>
      if h : 0 ≤ s.intReg label ∧ (s.intReg label).toNat < I.size then
        setInt next dst (I[(s.intReg label).toNat]'h.2)
      else fail next .inputLabelOutOfBounds
  | .loadInt dst address =>
      match addressOf (s.intReg address) with
      | none => fail next .negativeAddress
      | some a => setInt { next with touchedInt := insert a s.touchedInt }
          dst (s.intMemory a)
  | .storeInt address src =>
      match addressOf (s.intReg address) with
      | none => fail next .negativeAddress
      | some a => { next with
          intMemory := Function.update s.intMemory a (s.intReg src)
          touchedInt := insert a s.touchedInt }
  | .jump target => { next with pc := target }
  | .branchInt op left right yes no =>
      { next with pc := if compareInt op (s.intReg left) (s.intReg right) then yes else no }

  | .emit src => { next with output := s.intReg src :: s.output }
  | .halt => { next with status := .halted }

/-- The physical output buffer is written in reverse order. -/
def result {p : Program} (s : State p) : List ℤ := s.output.reverse

/-! ## Bit costs

Keeping the step and its cost together gives the same instruction cases
in the machine definition and in its independent specification. -/

/-- Number of bits in a word including its sign. -/
def bits (z : ℤ) := z.natAbs.size + 1

/-- Arithmetic charges inputs and output, with a squared logarithm for
multiplication, division and remainder. -/
def price (op : IntOperation) (x y : ℤ) : ℕ :=
  let n := bits x + bits y + bits (evaluateInt op x y)
  match op with
  | .add | .sub | .shl => n
  | .mul | .div | .mod => n * (n.log2+1)^2

variable {p : Program}

/-- Data cost of each instruction, including addresses and emitted words. -/
def payload (I : Input) (s : State p) : Instruction p.regs → ℕ
  | .intConst _ z => 2 * bits z
  | .intMove _ src => 2 * bits (s.intReg src)
  | .intBinary op _ a b => price op (s.intReg a) (s.intReg b)
  | .bitLength _ a => bits (s.intReg a) + bits (s.intReg a).natAbs.size
  | .inputSize _ => bits I.size
  | .inputWord _ a =>
    bits (s.intReg a) + 2 * bits (I[(s.intReg a).toNat]?.getD 0)
  | .loadInt _ a =>
    bits (s.intReg a) + 2 * bits (s.intMemory (s.intReg a).toNat)
  | .storeInt a b => bits (s.intReg a) + 2 * bits (s.intReg b)
  | .jump target => bits target
  | .branchInt _ a b yes no =>
    bits (s.intReg a) + bits (s.intReg b) + bits yes + bits no
  | .emit a => 2 * bits (s.intReg a)
  | .halt => 0

/-- Charge one additional step for every instruction. -/
def instructionCost (I : Input) (s : State p) (i : Instruction p.regs) := payload I s i + 1

end DSA.RAM
