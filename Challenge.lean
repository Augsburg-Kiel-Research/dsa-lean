/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Size
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Offline dynamic storage allocation

Theorems 1–5 of Klaus Jansen and Tobias Mömke, Hexagon 2612.11505v1.
The data are rational. Competing placements may use arbitrary real addresses.
One machine works for every instance and every admissible accuracy.
-/

namespace DSA

/-- Labels distinguish repeated requests. Lifetimes are nonempty and half-open. -/
structure Instance (ι : Type) where
  start : ι → ℚ
  stop : ι → ℚ
  height : ι → ℚ
  valid : ∀ i, start i < stop i
  pos : ∀ i, 0 < height i

namespace Instance

variable {ι : Type} (X : Instance ι)

/-- The request is live at its start and has left at its stop. -/
def Active (i : ι) (t : ℚ) : Prop := X.start i ≤ t ∧ t < X.stop i

instance (i : ι) (t : ℚ) : Decidable (X.Active i t) := by unfold Active; infer_instance

/-- Two lifetimes have a common point. -/
def Meet (i j : ι) : Prop := X.start i < X.stop j ∧ X.start j < X.stop i

/-- One bottom per request, independent of time. The bound also covers the empty family. -/
structure Fits (y : ι → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  bottom : ∀ i, 0 ≤ y i
  top : ∀ i, y i + X.height i ≤ H
  sep : ∀ i j, i ≠ j → X.Meet i j →
    y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i

/-- There is a placement within height H. -/
def Feasible (H : ℝ) : Prop := ∃ y, X.Fits y H

/-- A feasible placement within factor r of every feasible height. -/
def Approx (r : ℝ) (y : ι → ℝ) (H : ℝ) : Prop :=
  X.Fits y H ∧ ∀ T, X.Feasible T → H ≤ r * T

/-- The vector h gives integer heights in the same units as the input. -/
def Integral (X : Instance ι) (h : ι → ℕ) : Prop := ∀ i, X.height i = h i

variable [Fintype ι]

/-- The set of live labels. -/
def live (t : ℚ) : Finset ι := Finset.univ.filter fun i => X.Active i t

/-- The load can be computed without using real arithmetic. -/
def load (t : ℚ) : ℚ := ∑ i ∈ X.live t, X.height i

/-- Maximum load at a start event, or zero for an empty instance. -/
def peak : ℚ := (insert 0 (Finset.univ.image (fun i => X.load (X.start i)))).max'
  (Finset.insert_nonempty _ _)

end Instance

/-- Inverse accuracy rounded up. -/
def Rounding.accuracy (ε : ℚ) := ⌈1 / ε⌉₊

end DSA

/- The binary encodings are adapted from IntBinary.lean and Rat.lean in
CSLib Frontier under Apache 2.0. Copyright (c) 2026 Samuel Schlesinger
and Christian Reitwiessner. The authors include Karn Seth. -/
namespace DSA.Palomar
open Cslib.Encoding

/-- Integers in binary sign-magnitude form: the bit `z < 0` followed by the binary digits of the
magnitude `z.natAbs`, least significant first. Zero is encoded as `[false]` only. -/
def encIntBin : ℤ ↪ List Bool :=
  ⟨fun z => decide (z < 0) :: encNat z.natAbs, fun z w h => by
    have sign := decide_eq_decide.mp (List.cons.inj h).1
    have mag := encNat.injective (List.cons.inj h).2
    cases z <;> cases w
    · exact congrArg Int.ofNat mag
    · exact ((not_lt_of_ge (Int.natCast_nonneg _)) (sign.mpr (Int.negSucc_lt_zero _))).elim
    · exact ((not_lt_of_ge (Int.natCast_nonneg _)) (sign.mp (Int.negSucc_lt_zero _))).elim
    · exact congrArg Int.negSucc (Nat.succ.inj mag)⟩

/-- Binary encoding of rational numerator-denominator pairs `(q.num, q.den)`. -/
abbrev encRatData : ℤ × ℕ ↪ List Bool :=
  encProd encIntBin encNat

/-- Binary encoding of rational numbers `ℚ` as `(q.num, q.den)`. -/
def encRat : ℚ ↪ List Bool where
  toFun q := encRatData (q.num, q.den)
  inj' _ _ h :=
    Rat.ext (congrArg Prod.fst (encRatData.injective h))
      (congrArg Prod.snd (encRatData.injective h))

/-!
# Binary inputs and outputs

The tape starts with an accuracy, followed by a list of triples in input
order. A rational is encoded by a signed binary numerator and a positive
binary denominator in lowest terms. The output is one rational bottom per
input position. No optimum or comparison certificate is encoded.
-/

/-- The contents of a binary tape. -/
abbrev Tape := List Bool

/-- A request in the order start, stop, height. -/
abbrev Row := ℚ × ℚ × ℚ
/-- Accuracy followed by the ordered list of requests. -/
abbrev Data := ℚ × List Row

/-- Encode a single request as a framed triple. -/
def rowCode : Row ↪ Tape := encProd encRat (encProd encRat encRat)
/-- The accuracy and the entire list of requests, framed together. -/
def dataCode : Data ↪ Tape := encProd encRat (encList rowCode)
/-- Encode a list of rational addresses. -/
def outputCode : List ℚ ↪ Tape := encList encRat

variable {n : ℕ}

/-- Requests in the original order of their labels. -/
def rows (X : Instance (Fin n)) : List Row :=
  List.ofFn fun i => (X.start i, X.stop i, X.height i)

/-- The original binary input, without advice. -/
def input (ε : ℚ) (X : Instance (Fin n)) := dataCode (ε, rows X)
/-- One rational bottom for each label in the original order. -/
def output (y : Fin n → ℚ) := outputCode (List.ofFn y)

/-- The parameter used to state a running time on all tapes. A string
outside the input encoding receives the default parameter one. -/
noncomputable def parameter (w : Tape) : ℕ := by
  classical
  exact if h : ∃ p, dataCode p = w then Rounding.accuracy h.choose.1 else 1

end DSA.Palomar

namespace DSA.Palomar
open Turing.MultiTapeTM

/-- Theorem 1. A single deterministic machine, from its initial configuration on the
original input to its halting configuration with the requested placement.
The tape count, state space and time constants are fixed before the input. -/
theorem unrestricted :
    ∃ (a c b k : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
    ∀ {n : ℕ} (X : Instance (Fin n)) (ε : ℚ), 0 < ε → ε ≤ 1 →
    ∃ (y : Fin n → ℚ) (C : ℚ) (p : tm.RunPath (input ε X)),
      p.head = Turing.wordsCfg (input ε X) (some tm.q₀) (fun _ => []) [] ∧
      p.last = Turing.wordsCfg (input ε X) none (fun _ => []) (output y) ∧
      (let d := ⌈1 / ε⌉₊
       p.time ≤ b * (2 ^ (2 ^ (a * d * (d.log2+1))) * ((input ε X).length+1)^c)) ∧
      X.Fits (fun i => (y i : ℝ)) C ∧
      (∀ (v : Fin n → ℝ) (H : ℝ), X.Fits v H → (C : ℝ) ≤ (1+ε)*H) ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, y i = b) := by sorry

end DSA.Palomar

namespace DSA.Palomar
open Cslib.Encoding Turing.MultiTapeTM

/-- A fixed deterministic binary machine computes a tape function. Its time and space
are polynomial in the parameter and the bit length of the entire encoded input,
including the supplied placement for a recovery machine. -/
def polynomialTape {α : Type} (f : α → Tape) (code : α ↪ Tape) (d : α → ℕ) : Prop :=
  ∃ c b : ℕ, let cost := fun x => c * (d x + 1) * (4 * d x + 4 + 2 * (code x).length)^b
    ComputableTidilyInTimeAndSpace f code encBits cost cost

/-- The construction receives the original input. Recovery also receives the list
of rational bottoms. Neither machine is given a unary accuracy parameter. -/
def efficient (f : Tape → Tape) (g : Tape × Tape → Tape) : Prop :=
  polynomialTape f encBits parameter ∧
  polynomialTape g (encProd encBits encBits) (parameter ∘ Prod.fst)

/-- Positive integer heights, integral peak, and explicit bounds on the peak's
binary length and on the number of different heights. -/
def sizeBounds (d : ℕ) {m : ℕ} (Z : Instance (Fin m)) : Prop :=
  (∃ h : Fin m → ℕ, Z.Integral h ∧ ∀ i, 0 < h i) ∧
  Z.peak = ↑⌈Z.peak⌉₊ ∧
  (2 * ⌈Z.peak⌉₊).log2 ≤ 18350088194 * d * (d.log2 + 1) ∧
  (Finset.univ.image Z.height).card ≤ 150323855360001 * d^2 * (d.log2 + 1)

/-- Theorem 2. A single integer instance suffices. Recovery multiplies the
approximation factor of any supplied rational placement by at most 1 + ε. -/
theorem integerReduction :
    ∃ (f : Tape → Tape) (g : Tape × Tape → Tape), efficient f g ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (Z : Instance (Fin m)), 0 < m ∧ m ≤ n ∧
        f (input ε X) = encList rowCode (rows Z) ∧ sizeBounds ⌈1 / ε⌉₊ Z ∧
        ∀ (a : ℝ), 0 ≤ a → ∀ (y : Fin m → ℚ) (C : ℝ),
          Z.Approx a (fun i => (y i : ℝ)) C →
          ∃ (z : Fin n → ℚ) (B : ℝ), g (input ε X, output y) = output z ∧
            X.Approx (a * (1 + ε)) (fun i => (z i : ℝ)) B := by sorry

end DSA.Palomar

/-! ## The serial bit-cost RAM

The code, register counts and network are fixed independently of the input.
Only integer instructions inspect words. Programs cannot read the clock or fuel. -/

namespace DSA.RAM

/-- The six allowed binary integer operations. -/
inductive IntOperation where
  | add | sub | mul | div | mod | shl
  deriving DecidableEq

/-- The three integer tests used in conditional jumps. -/
inductive Comparison where
  | equal | less | lessEqual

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

/-- A finite instruction array with a fixed number of registers. -/
structure Program where
  regs : ℕ
  code : Array (Instruction regs)

/-- Termination and failure are distinct absorbing statuses. -/
inductive Status where
  | running | halted | fault

/-- The four exceptional conditions that stop execution without success. -/
inductive FaultReason where
  | instructionOutOfBounds
  | negativeAddress
  | zeroDivisor
  | inputLabelOutOfBounds

/-- The program counter, registers and memory start at zero. Time counts bit operations. -/
structure State (p : Program) where
  pc : ℕ := 0
  intReg : Fin p.regs → ℤ := fun _ => 0
  intMemory : ℕ → ℤ := fun _ => 0
  touchedInt : Finset ℕ := ∅
  output : List ℤ := []
  status : Status := .running
  faultReason : Option FaultReason := none
  time : ℕ := 0

/-- An input bank holds signed binary integers. -/
abbrev Input := Array ℤ

/-- Start with blank memory and empty output. -/
def initialState (p : Program) : State p := {}

/-- A negative integer does not denote a valid RAM address. -/
def addressOf (z : ℤ) : Option ℕ :=
  if 0 ≤ z then some z.toNat else none

/-- Evaluate the branch test on the old register values. -/
def compareInt (op : Comparison) (x y : ℤ) : Bool :=
  match op with
  | .equal => decide (x = y)
  | .less => decide (x < y)
  | .lessEqual => decide (x ≤ y)

/-- Arithmetic over unbounded integers. A left shift multiplies by a power of two. -/
def evaluateInt (op : IntOperation) (x y : ℤ) : ℤ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .mod => x % y
  | .shl => x * 2 ^ y.toNat

/-- Record an abnormal stop. -/
def fail {p : Program} (s : State p) (why : FaultReason) : State p :=
  { s with status := .fault, faultReason := some why }

/-- Write a single register. -/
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

/-- Magnitude length plus one sign bit. -/
def bits (z : ℤ) := z.natAbs.size + 1

/-- Charge both operands and the result, with a squared log factor for products, division and remainder. -/
def price (op : IntOperation) (x y : ℤ) : ℕ :=
  let n := bits x + bits y + bits (evaluateInt op x y)
  match op with
  | .add | .sub | .shl => n
  | .mul | .div | .mod => n * (n.log2+1)^2

variable {p : Program}

/-- Data cost, including address lengths, jump targets and output. -/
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

/-- Each instruction also costs one step. -/
def instructionCost (I : Input) (s : State p) (i : Instruction p.regs) := payload I s i + 1

/-- Advance the bit clock independently of the registers. -/
def charge (before after : State p) (cost : ℕ) : State p :=
  {after with time := before.time + cost}

/-- A halted or faulting machine stays put. An invalid program counter causes a fault. -/
def step (I : Input) (s : State p) : State p :=
  match s.status with
  | .halted => s
  | .fault => s
  | .running =>
    match p.code[s.pc]? with
    | none => charge s (fail s .instructionOutOfBounds) 1
    | some i => charge s (execute p I i s) (instructionCost I s i)

/-- Apply as many steps as the external fuel permits. -/
def run (I : Input) : ℕ → State p → State p
  | 0, s => s
  | n+1, s => run I n (step I s)

/-- Observe execution from the initial state. -/
def runFor (p : Program) (I : Input) (fuel : ℕ) := run I fuel (initialState p)

/-- Input size in bits. -/
def inputLength (I : Input) := (I.toList.map bits).sum

end DSA.RAM

namespace DSA.RAM.Peak.Pipeline
/-- Total length of an emitted stream in bits. -/
def volume (xs : List ℤ) := (xs.map bits).sum

/-- One stage reports success, its output, its time and its input volume. -/
structure Report where
  ok : Bool
  values : List ℤ
  time : ℕ
  traffic : ℕ

/-- Only a halt counts as success. -/
def runStage (b : Program) (I : Input) (k : ℕ) : Report :=
  let s := runFor b I k
  ⟨match s.status with | .halted => true | _ => false,result s,s.time,inputLength I⟩

namespace Bank

/-- A fixed tree of input ports, processors, serial forks and tests for empty input. -/
inductive Network
  | left
  | right
  | cpu (p : Program) (source : Network)
  | fork (a b : Network)
  | whenEmpty (a b : Network)

namespace Network

/-- Count all nodes of the tree, including both alternatives. -/
def size : Network → ℕ
  | .left | .right => 1
  | .cpu _ a => size a + 1
  | .fork a b | .whenEmpty a b => size a + size b + 1

/-- Observation of a network through its status, emitted words and total time. -/
structure State where
  ok : Bool
  out : List ℤ
  time : ℕ

/-- Forks run both children in sequence and concatenate their streams.
Only the empty-input test selects a branch. -/
def run (I J : Input) (k : ℕ) : Network → State
  | .left => ⟨true,I.toList,1⟩
  | .right => ⟨true,J.toList,1⟩
  | .cpu p src =>
    let a := run I J k src
    let b := runStage p a.out.toArray k
    ⟨a.ok && b.ok,b.values,a.time+b.time+1⟩
  | .fork a b =>
    let x := run I J k a
    let y := run I J k b
    ⟨x.ok && y.ok,x.out++y.out,x.time+y.time+1⟩
  | .whenEmpty a b =>
    let r := if I.size = 0 then run I J k a else run I J k b
    ⟨r.ok,r.out,r.time + (3*bits I.size+10)⟩

/-- Only emitted words can be concatenated at a port. -/
def emits : Network → Bool
  | .left | .right => false
  | .cpu _ _ => true
  | .fork a b | .whenEmpty a b => emits a && emits b

/-- At every fork both streams must be produced by emitters. -/
def wired : Network → Bool
  | .left | .right => true
  | .cpu _ a => wired a
  | .fork a b => wired a && wired b && emits a && emits b
  | .whenEmpty a b => wired a && wired b

end Network
end Bank
end DSA.RAM.Peak.Pipeline

namespace DSA
variable {n : ℕ}

/-- Starts, followed by stops, with endpoints ordered by request index in each part. -/
def Near.ends (X : Instance (Fin n)) : Fin n ⊕ Fin n → ℚ := Sum.elim X.start X.stop

namespace RAM

namespace Sorting
/-- A table of rational keys indexed from zero. -/
abbrev Key := ℕ → ℚ
/-- Encode the first n keys as signed numerator and positive denominator pairs. -/
def input (v : Key) (n : ℕ) :=
  Array.ofFn fun i : Fin (2*n) => if i.val%2 = 0 then (v (i.val/2)).num else ((v (i.val/2)).den:ℤ)
/-- Index the two endpoint lists consecutively. -/
def Ranks.endpoint (X : Instance (Fin n)) (i : ℕ) :=
  if h : i < n+n then Near.ends X (finSumFinEquiv.symm ⟨i,h⟩) else 0

end Sorting

/-- The left bank holds the endpoints. -/
def Peak.Pipeline.endpoints (X : Instance (Fin n)) := Sorting.input (Sorting.Ranks.endpoint X) (n+n)

/-- The right bank holds the accuracy followed by the request heights in the same encoding. -/
def Height.input (X : Instance (Fin n)) (ε : ℚ) : Input :=
  Array.ofFn fun i : Fin (2*n+2) =>
    let x := if h : i.val < 2 then ε else
      X.height ⟨i.val / 2 - 1, by
        have lo : 1 ≤ i.val / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
          (by simpa only [Nat.one_mul] using Nat.le_of_not_gt h)
        apply (Nat.sub_lt_iff_lt_add lo).2
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n]
        exact i.isLt⟩
    if i.val % 2 = 0 then x.num else (x.den:ℤ)

/-- Emit the natural bottom indices in input order. -/
def Exact.output (y : Fin n → ℕ) := List.ofFn (fun i => (y i:ℤ))

end RAM
end DSA

namespace DSA.Palomar
open DSA.RAM DSA.RAM.Peak.Pipeline DSA.RAM.Peak.Pipeline.Bank

set_option exponentiation.threshold 512 in
/-- Theorem 3. A fixed serial RAM computes a placement in nearly linear bit time
for fixed accuracy. A shared signed exponent scales the integer output indices.
For integral heights, flooring these dyadic addresses also works. -/
theorem nearlyLinear :
    ∃ storage : Network, storage.size ≤ 512 ∧ storage.wired = true ∧ storage.emits = true ∧
    ∃ C A : ℕ, ∀ {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      let I := endpoints X
      let J := Height.input X ε
      let L := inputLength I + inputLength J
      let d := ⌈1/ε⌉₊
      let T := C * 2^(2^(A*d*(d.log2+1))) * (L+1)*((L+1).log2+2)^306
      let r := storage.run I J T
      r.ok = true ∧ r.time ≤ T ∧ volume r.out ≤ r.time ∧
        (∀ k ≥ r.time, storage.run I J k = r) ∧
        ∃ (e : ℤ) (y : Fin n → ℕ) (H : ℝ), r.out = e :: Exact.output y ∧
          (∀ i, y i ≤ 64*n^2*d) ∧
          X.Approx (1+ε) (fun i => (2:ℝ)^e * y i) H ∧
          (∀ h, X.Integral h →
            X.Approx (1+ε) (fun i => (⌊(2:ℝ)^e * y i⌋₊ : ℝ)) H) := by
  sorry

end DSA.Palomar

namespace DSA.Palomar
open Cslib.Encoding Turing.MultiTapeTM

/-- The queue identifier consists of a height and four natural numbers. -/
abbrev QueueId := ℚ × ℕ × ℕ × ℕ × ℕ

/-- Encode the reduced requests and the corresponding queue identifiers in
the same order. The first and third natural numbers use unary notation. -/
def queueCode : List Row × List QueueId ↪ Tape :=
  let unary : ℕ ↪ Tape := ⟨fun n => List.replicate n true,
    fun _ _ h => by simpa using congrArg List.length h⟩
  let key := encProd encRat (encProd unary (encProd encNat (encProd unary encNat)))
  encProd (encList rowCode) (encList key)

/-- A polynomial in the accuracy parameter alone bounding the number of queues. -/
def queueLimit (d : ℕ) : ℕ :=
  let k := 150323855360001 * (4*d)^2 * (4*d+1)
  let l := 18350088194 * (4*d) * (4*d+1)
  let p := 64 * k * d
  let u := 3 * (4*p+1)
  k * (p * ((u+1) * ((l+1) * (2 * (p*p*u)))))

/-- Theorem 4. Sorting each queue by start, breaking ties by end, makes both
endpoints nondecreasing. All requests in a queue have the same height. -/
theorem queueReduction :
    ∃ (f : Tape → Tape) (g : Tape × Tape → Tape), efficient f g ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      let d := ⌈1 / ε⌉₊
      ∃ (m : ℕ) (Z : Instance (Fin m)) (id : Fin m → QueueId), 0 < m ∧ m ≤ n^2 ∧
        f (input ε X) = queueCode (rows Z, List.ofFn id) ∧ sizeBounds (4*d) Z ∧
        (∀ i j, id i = id j → Z.height i = Z.height j ∧
          (Z.start i < Z.start j → Z.stop i ≤ Z.stop j)) ∧
        (Finset.univ.image id).card ≤ queueLimit d ∧
        ∀ (a : ℝ), 1 ≤ a → ∀ (y : Fin m → ℚ) (C : ℝ),
          Z.Approx a (fun i => (y i : ℝ)) C →
          ∃ (z : Fin n → ℚ) (B : ℝ), g (input ε X, output y) = output z ∧
            X.Approx (a * (1 + ε)) (fun i => (z i : ℝ)) B := by sorry

/-- Theorem 5. A polynomial-time packing with additive excess E above the
peak L. Here h is the largest height and k is the bit length of floor(L/h).
Taking eleventh powers keeps the inequality rational. -/
theorem smallRequests :
    ∃ (pack : List Row → List ℚ) (c b : ℕ),
      ComputableInTimeAndSpaceOfLength pack (encList rowCode) outputCode
        (fun N => c * (N+1)^b) (fun N => c * (N+1)^b) ∧ pack [] = [] ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)),
        let L := X.peak
        let h := ((rows X).map (fun r => r.2.2)).foldr max 0
        let k := (⌊L / h⌋₊).log2 + 1
        ∃ (y : Fin n → ℚ) (E : ℚ), pack (rows X) = List.ofFn y ∧
          X.Fits (fun i => (y i : ℝ)) (↑(L+E) : ℝ) ∧ 0 ≤ E ∧
          E^11 ≤ (10^27)^11 * h^3 * (k : ℚ)^12 * L^8 := by sorry

end DSA.Palomar

/-! ## Quantitative results for the combined draft

The first two implications isolate the recovery and decision calculations.
The final statement concerns the explicit reduction from formulas. -/

namespace DSA.Hardness

namespace Ranks
/-- Use the same natural power instance as in the elementary rank file. -/
def digit (x i : ℕ) : ℕ :=
  x / (@HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@instPowNat ℕ instNatPowNat)) 2 i) % 2
def classCode (q i : ℕ) : ℕ := if i < q then 0 else 1

end Ranks

namespace Decode
open Finset

structure Batch (U : ℕ) where
  count : ℕ
  height : Fin count → ℕ
  lower : ∀ i, U - 1 ≤ height i

def Batch.load {U : ℕ} (a : Batch U) := ∑ i, a.height i

structure Slots (m R D U k : ℕ) (Room : Type*) [Fintype Room] where
  rooms : Fintype.card Room + R = m
  initial : Fin 4 → Room → ℕ
  init_fit : ∀ t r, initial t r ≤ 4 * U
  init_outside : Fin 4 → ℕ
  init_out_fit : ∀ t, init_outside t ≤ 4 * R * U + D
  init_active : ∀ t, (∑ r, initial t r) + init_outside t = m * (4 * U)
  inside : Fin k → Room → Batch U
  outside : Fin k → Batch U
  in_fit : ∀ t r, (inside t r).load ≤ 4 * U
  out_fit : ∀ t, (outside t).load ≤ 4 * R * U + D
  active : ∀ t, (∑ r, (inside t r).count) + (outside t).count = 4 * m

variable {m R D U k L q : ℕ} {Room : Type*} [Fintype Room]

namespace Slots
variable (a : Slots m R D U k Room)

def slack (r : Room) := ∑ t, (4 * U - a.initial t r)

/-- Total number of absent requests at the subsequent checkpoints. -/
def missing (r : Room) := ∑ t, (4 - (a.inside t r).count)

def regular := univ.filter (fun r => a.slack r + a.missing r = 0)

end Slots
end Decode


namespace Spacing
open Finset
structure Scan (K D J : ℕ) where
  tested : Finset ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  top : ∀ p ∈ tested, hi p ≤ K + D
  apart : ∀ p ∈ tested, ∀ q ∈ tested, p ≠ q → hi p ≤ lo q ∨ hi q ≤ lo p
  busy : Fin J → Finset ℕ
  inside : ∀ j, busy j ⊆ range (K + D)
  load : ∀ j, (busy j).card = K

variable {K D J a B u e R z ℓ L m : ℕ}

namespace Scan

variable (s : Scan K D J)

def free (p : ℕ) (j : Fin J) : Finset ℕ :=
  Ico (s.lo p) (s.hi p) \ s.busy j

def failed (a : ℕ) : Finset ℕ :=
  s.tested.filter (fun p => ∃ j, a ≤ (s.free p j).card)
end Scan
end Spacing

namespace Address
open Ranks
def Change (U stop start : ℕ) : Prop :=
  ∀ t : ℕ, 3 * (U-1) + (if t < stop then U-1 else 0) +
    (if start ≤ t then U-1 else 0) ≤ 4 * U

/-- At the comparison checkpoint two roles are normal, one has
grown by `a`, and the other has shrunk by `b`. -/
def Compare (U a b : ℕ) : Prop :=
  2 * U + (U+a) + (U-b) ≤ 4 * U

variable {U m L q : ℕ} {Room : Type*}
structure Pair (Room : Type*) (U m L : ℕ) where
  x : ℕ → Room → Fin m
  y : ℕ → Room → Fin m
  advancing : ∀ t r, Change U (x t r).val (x (t+1) r).val
  receding : ∀ t r, Change U (m-1-(y t r).val) (m-1-(y (t+1) r).val)
  left : ℕ → ℕ
  right : ℕ → ℕ
  anchor : ℕ
  finish : ℕ
  before : ∀ j < L, left j ≤ anchor
  after : ∀ j < L, anchor ≤ right j
  ends : anchor ≤ finish
  left_order : ∀ i j, i < j → j < L → left i ≤ left j
  right_order : ∀ i j, i < j → j < L → right j ≤ right i
  left_load : ∀ r j, j < L → Compare U
    (digit (y (left j) r).val (L-(j+1))) (digit (x (left j) r).val (L-(j+1)))
  right_load : ∀ r j, j < L → Compare U
    (digit (x (right j) r).val (L-(j+1))) (digit (y (right j) r).val (L-(j+1)))
  owner : Fin m → Option Room
  placed : ∀ r, owner (x anchor r) = some r

namespace Pair

variable (p : Pair Room U m L)

def rank := p.x p.anchor

def Middle (t : ℕ) : Prop := p.anchor ≤ t ∧ ∀ j < L, t ≤ p.right j
end Pair

structure Trace (Room : Type*) (U L : ℕ) (v w : Fin 3 → Fin m → Fin q) where
  triple : Pair Room U m L
  coord : Fin 3 → Pair Room U m L
  switchX : ∀ (g : Fin 2) r, Change U
    (classCode q ((coord g.castSucc).x (coord g.castSucc).finish r).val)
    (classCode q ((coord g.succ).x 0 r).val)
  switchY : ∀ (g : Fin 2) r, Change U
    (1 - classCode q ((coord g.castSucc).y (coord g.castSucc).finish r).val)
    (1 - classCode q ((coord g.succ).y 0 r).val)
  forward : ∀ g r j, j < L → ∃ t s, triple.Middle t ∧ (coord g).Middle s ∧ Compare U
    (digit (v g (triple.x t r)).val (L-(j+1))) (digit (w g ((coord g).x s r)).val (L-(j+1)))
  backward : ∀ g r j, j < L → ∃ t s, triple.Middle t ∧ (coord g).Middle s ∧ Compare U
    (digit (w g ((coord g).x s r)).val (L-(j+1))) (digit (v g (triple.x t r)).val (L-(j+1)))

end Address

open Finset

/-- Data from the list trimming and room tests. The prefix provides
local bounds on the counts before and after each ternary division.
The suffix supplies the loads, rank readings and bit comparisons.
The existence of these data for a constructed DSA input is a separate
geometric obligation. -/
def Observations {m q : ℕ} (v : Fin 3 → Fin m → Fin q) (L z ℓ K D : ℕ) : Prop :=
  ∃ (u e : ℕ → ℕ) (R : ℕ) (s : Spacing.Scan K D 1)
    (a : Decode.Slots m R D (210*L) (56*L+8) (Fin (m-R)))
    (w : Fin 3 → Fin m → Fin q),
    u z + 3 * e z = 0 ∧
    (∀ i, z ≤ i → i < ℓ → ∃ red blue : Spacing.Scan K D 5,
      let a := 120 * L * 3 ^ (ℓ - i - 1)
      let fr := (red.failed a).card
      let fb := (blue.failed a).card
      u (i+1) ≤ 3 * (u i + 2 * e i + 3 * fr + fb) ∧
      e (i+1) ≤ e i + 2 * fr + 2 * fb) ∧
    (∀ p ∈ s.tested, (Ico (s.lo p) (s.hi p) ∩ s.busy 0).card = 840*L) ∧
    m ≤ s.tested.card + u ℓ + e ℓ ∧
    R = m - (s.tested.filter (fun p => s.hi p - s.lo p = 840*L)).card ∧
    (∀ g p, p.val < q → (w g p).val = p.val) ∧
    Nonempty (Address.Trace (↥a.regular) (210*L) L v w)

end DSA.Hardness

namespace DSA.Palomar
open DSA.Hardness

/-- Quantitative recovery, conditional on the prefix and test observations
for small excess. Every real packing yields a matching. A lower bound on
the deficit of every matching implies the logarithmic height gap. -/
theorem matchingRecovery {ι : Type} [Fintype ι] {X : Instance ι} {h : ι → ℕ}
    {m q K L z ℓ : ℕ} {v : Fin 3 → Fin m → Fin q}
    (hi : X.Integral h) (hk : X.peak = K) (hm : 2 ≤ m) (hq : q ≤ m)
    (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L))
    (hK : K = (2*m-1) * (840*L))
    (obs : ∀ D : ℕ, 7 * 3^z * D < K → ∀ y : ι → ℕ,
      X.Fits (fun j => (y j : ℝ)) ((K+D : ℕ) : ℝ) → Observations v L z ℓ K D)
    {H : ℝ} (hf : X.Feasible H) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + 9 * (⌊H⌋₊ - K) ∧
      ∀ γ : ℝ, 0 ≤ γ → γ * m ≤ ((q - M.card : ℕ) : ℝ) →
        (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ H := by sorry

/-- At the chosen accuracy, comparing the returned height with the threshold
decides the input. The comparison uses only the peak and the denominator. -/
theorem gapDecision {S K A C : ℕ} {c : ℝ} {ι : Type} [Fintype ι]
    {X : Instance ι} {yes : Prop} (hS : 2 ≤ S) (hK : 2 ≤ K) (hsize : K ≤ S ^ A)
    (hC : A < C) (hgap : (A : ℝ) < C * c) (hpeak : X.peak = K)
    (hyes : yes → X.Feasible K)
    (hno : ¬yes → ∀ T, X.Feasible T → (1 + c / (Real.log K / Real.log 2)) * K ≤ T) :
    let d := C * Nat.clog 2 S
    0 < d ∧ K ≤ 2 ^ d ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S ∧
    1 / (d : ℝ) < c / (Real.log K / Real.log 2) ∧
    ∀ y H, X.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * X.peak ↔ yes) := by sorry

/-- For every list length there is an explicit double cover with a linear
matching deficit. The assertion includes the isolated padding triples. -/
theorem doubleCover (m : ℕ) :
    ∃ (q : ℕ) (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ),
      q ≤ m ∧ (∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
      ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m / 4 ≤ q := by sorry

/-- Basic gap reduction for formulas with three literal positions per clause.
The same timed instance works for all budgets and gap parameters. Its
constant-load variant has exactly the same feasible real heights. -/
theorem formulaGap {M V : ℕ} (hM : 0 < M) (f : Fin M × Fin 3 → Fin V)
    (want : Fin M × Fin 3 → Bool) :
    let ℓ := Nat.clog 3 (2*(21*M)-1)
    let m := 21*M + ((3^ℓ+1)/2-21*M)
    let L := Nat.clog 2 m
    let z := max 1 (Nat.clog 3 L)
    let K := (2*m-1)*(840*L)
    let n := (56*L+25)*m+3^z-7
    let T := 56*L*m+17+5*((3^z-1)/2)+8*(ℓ-z)
    let bad := fun a : Fin V → Bool =>
      (Finset.univ.filter fun c : Fin M => ∀ j : Fin 3, a (f (c,j)) ≠ want (c,j)).card
    21*M ≤ m ∧ m ≤ 63*M ∧ 2*m-1 = 3^ℓ ∧ 2 ≤ K ∧
    ∃ (ι : Type) (_ : Fintype ι) (I : Instance ι),
      Fintype.card ι = n ∧ I.peak = K ∧
      (∀ i, ∃ s e h : ℕ, I.start i = s ∧ I.stop i = e ∧ e ≤ T ∧ I.height i = h) ∧
      (I.Feasible K ↔ ∃ a : Fin V → Bool, ∀ c : Fin M, ∃ j : Fin 3, a (f (c,j)) = want (c,j)) ∧
      (∀ b : ℕ, (∀ v, (Finset.univ.filter fun i => f i = v).card ≤ b) →
        let r := max 1 (b/2)
        (∀ H, I.Feasible H → ∃ a, bad a ≤ r * (9*(⌊H⌋₊ - K))) ∧
        ∀ β : ℝ, 0 < β → (∀ a, β*M ≤ bad a) → ∀ H, I.Feasible H →
          (1 + (β / (((63 : ℕ) : ℝ) * (r : ℝ)) / 15120) / (Real.log K / Real.log 2)) * K ≤ H) ∧
      ∃ (κ : Type) (_ : Fintype κ) (Z : Instance κ),
        n ≤ Fintype.card κ ∧ Fintype.card κ ≤ n + m*(56*L*m+16) ∧
        (∀ i, ∃ s e h : ℕ, Z.start i = s ∧ Z.stop i = e ∧ e ≤ T ∧ Z.height i = h) ∧
        Z.peak = K ∧ (∀ t : ℚ, 0 ≤ t → t < T → Z.load t = K) ∧
        ∀ H, Z.Feasible H ↔ I.Feasible H := by sorry

end DSA.Palomar

namespace DSA.Palomar
open Cslib.Encoding Turing.MultiTapeTM

/-- Each pair gives a variable number and its satisfying value.
The outer list is a conjunction and each inner list a disjunction. -/
abbrev Clauses := List (List (ℕ × Bool))

def holds (φ : Clauses) : Prop :=
  ∃ a : ℕ → Bool, (φ.all fun C => C.any fun z => a z.1 == z.2) = true

/-- Endpoints and heights are binary, with the original list order. -/
abbrev Jobs := List (ℕ × ℕ × ℕ)

def wellFormed (s : Jobs) : Prop :=
  ∀ i : Fin s.length, (s.get i).1 < (s.get i).2.1 ∧ 0 < (s.get i).2.2

def decodeJobs (s : Jobs) (h : wellFormed s) : Instance (Fin s.length) where
  start i := (s.get i).1
  stop i := (s.get i).2.1
  height i := (s.get i).2.2
  valid i := by exact_mod_cast (h i).1
  pos i := by exact_mod_cast (h i).2

/-- One deterministic polynomial-time machine takes an arbitrary CNF
to a list of integer requests. No gap or incidence promise is required
on the input. All height comparisons allow arbitrary real placements. -/
theorem satGap :
    ∃ (c : ℝ) (r : Clauses → Jobs) (t s : ℕ → ℕ), 0 < c ∧
      (∃ a b : ℕ, ∀ n, t n ≤ a * (n+1)^b) ∧ (∃ a b : ℕ, ∀ n, s n ≤ a * (n+1)^b) ∧
      ComputableInTimeAndSpaceOfLength r (encList (encList (encProd encNat encBool)))
        (encList (encProd encNat (encProd encNat encNat))) t s ∧
      ∀ φ : Clauses, ∃ (K : ℕ) (h : wellFormed (r φ)),
        let I := decodeJobs (r φ) h
        let H := ((r φ).map (fun j => j.2.2)).toFinset
        2 ≤ K ∧ I.peak = K ∧ 10*(r φ).length ≤ K ∧ K ≤ 30*(r φ).length ∧
        (∀ i, ((r φ).get i).2.1 ≤ (r φ).length) ∧ H.card ≤ 5*Nat.clog 2 K+10 ∧
        (∀ j ∈ H, 16*Nat.clog 2 K ≤ j ∧ j*Nat.clog 2 K ≤ 39*K) ∧
        (holds φ → I.Feasible K) ∧
        (¬holds φ → ∀ B, I.Feasible B → (1+c/(Real.log K / Real.log 2))*K ≤ B) := by sorry

end DSA.Palomar
