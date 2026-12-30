/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineMachine
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-!
# Execution model for Theorem 3

`Network.algorithm p` is a fixed serial network of binary RAMs with at
most 512 nodes. The same program handles every instance and every rational
`0 < ε ≤ 1`. Its two read-only input banks have the following format.

* `endpoints X` consists of the `n` starts followed by the `n` stops, each
  group in request order. Each rational contributes its signed numerator
  and positive denominator, so this bank contains `4*n` words.
* `Height.input X ε` holds the same encoding of `ε`, then of the `n` heights
  in request order, a total of `2*n+2` words.

The machine emits a signed exponent `e` and `n` natural numbers `y i` in
request order. Request `i` starts at vertical coordinate `2^e * y i` with
`y i ≤ 64*n^2*d` and `d = ⌈1/ε⌉`. On the empty instance it emits just zero.

Each `cpu` runs an actual fixed `RAM.Program` with fresh registers and work
memory. `RAM.instructionCost` charges a positive cost for every instruction,
including the bit lengths of addresses and transferred data for memory
operations. Binary arithmetic pays for both operands and the result,
with an extra squared logarithmic factor for multiplication, division and
remainder. The cost of `emit` includes twice the word's bit length.

A bank of emitted words becomes a read-only input bank. A `fork` runs its
children serially into one output bank. The list append in `Network.run`
describes this stream order. The lemma `serial_output` below justifies
continuing an existing output stream without changing execution costs.
`Network.stream` formalizes this alternative implementation by passing
the physical output buffer directly from one child to the next.
`Network.stream_run` proves that both implementations agree on status,
result and cost. `Network.output_cost` bounds emitted bits by charged time.
`Network.wired` forbids appending raw inputs. Both children are charged,
including any repeated subcomputations. Even taking or dropping a prefix
uses a compiled RAM program (`port`) that reads and emits the selected words.
The only external branch checks whether the endpoint bank is empty and
charges for reading the bank length.

Let `L` be the sum of the signed bit lengths (magnitude size plus one) of
all words in both input banks. Given a verified reduction kernel, the bound
is `T = C * 2^(2^(A*d*(d.log2+1))) * (L+1) * ((L+1).log2+2)^306`
for fixed constants `C,A`. Fuel bounds the number of steps available to each
processor and is invisible to its instructions. `Network.stable` proves that
every successful execution is unchanged at any fuel at least its total bit
time. In particular `theorem3_stable` applies for every fuel at least `T`.
-/

variable {b : Program} {I J : Input} {k m : ℕ} {a : Network}

private def buffered (s : RAM.State b) (buf : List ℤ) := {s with output := s.output ++ buf}

private theorem buffered_execute (I : Input) (i : Instruction b.regs)
    (s : RAM.State b) (buf : List ℤ) :
    execute b I i (buffered s buf) = buffered (execute b I i s) buf := by
  cases i <;> simp only [execute,show (buffered s buf).intReg = s.intReg from rfl] <;> try rfl
  all_goals split <;> rfl

private theorem buffered_step (I : Input) (s : RAM.State b) (buf : List ℤ) :
    step I (buffered s buf) = buffered (step I s) buf := by
  have hc : ∀ i, instructionCost I (buffered s buf) i = instructionCost I s i := by
    intro i
    cases i <;> rfl
  simp only [step,show (buffered s buf).status = s.status from rfl,
    show (buffered s buf).pc = s.pc from rfl]
  split <;> try rfl
  split
  · rfl
  rw [buffered_execute,hc]
  rfl

private theorem buffered_run (I : Input) (k : ℕ) (s : RAM.State b) (buf : List ℤ) :
    RAM.run I k (buffered s buf) = buffered (RAM.run I k s) buf := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [RAM.run,RAM.run,buffered_step,ih]

/-- Emitting into an existing output bank appends exactly the new words.
The complete processor state apart from the output is unchanged. -/
theorem serial_output (b : Program) (I : Input) (k : ℕ) (prior : List ℤ) :
    let s := runFor b I k
    let t := RAM.run I k {initialState b with output := prior.reverse}
    result t = prior ++ result s ∧ {t with output := s.output} = s := by
  dsimp only
  rw [show ({initialState b with output := prior.reverse} : RAM.State b) =
    buffered (initialState b) prior.reverse from rfl,buffered_run]
  exact ⟨by simp [result,buffered,runFor],rfl⟩

/-- A second semantics using the physical, reverse-order output buffer.
Only a processor reads the preceding bank in logical order. In a fork
the second processor inherits the first processor's write buffer. -/
def Network.stream (I J : Input) (k : ℕ) : Network → List ℤ → Network.State
  | .left, _ => ⟨true,I.toList.reverse,1⟩
  | .right, _ => ⟨true,J.toList.reverse,1⟩
  | .cpu p a, buf =>
    let x := stream I J k a []
    let s := RAM.run x.out.reverse.toArray k {initialState p with output := buf}
    ⟨x.ok && (match s.status with | .halted => true | _ => false),s.output,x.time+s.time+1⟩
  | .fork a b, buf =>
    let x := stream I J k a buf
    let y := stream I J k b x.out
    ⟨x.ok && y.ok,y.out,x.time+y.time+1⟩
  | .whenEmpty a b, buf =>
    let r := if I.size = 0 then stream I J k a buf else stream I J k b buf
    ⟨r.ok,r.out,r.time + (3*bits I.size+10)⟩

theorem Network.stream_spec (I J : Input) (k : ℕ) (buf : List ℤ) (hw : a.wired = true)
    (hb : a.emits = true ∨ buf = []) :
    a.stream I J k buf =
      let r := a.run I J k
      {r with out := r.out.reverse ++ buf} := by
  induction a generalizing buf with
  | left | right =>
    simp only [Network.emits,Bool.false_eq_true,false_or] at hb
    simp [Network.stream,Network.run,hb]
  | cpu p a ih =>
    have hp : ({initialState p with output := buf} : RAM.State p) =
        buffered (initialState p) buf := rfl
    simp only [Network.stream,ih [] hw (.inr rfl),List.append_nil,List.reverse_reverse,
      hp,buffered_run,Network.run,runStage,runFor,result]
    rfl
  | fork a b ia ib =>
    simp only [Network.wired,Bool.and_eq_true] at hw
    simp only [Network.stream,ia buf hw.1.1.1 (.inl hw.1.2),ib _ hw.1.1.2 (.inl hw.2),
      Network.run,List.reverse_append,List.append_assoc]
  | whenEmpty a b ia ib =>
    simp only [Network.wired,Bool.and_eq_true] at hw
    simp only [Network.emits,Bool.and_eq_true] at hb
    by_cases he : I.size = 0
    · simp only [Network.run,Network.stream,ite_eq_left he,ia buf hw.1 (hb.imp_left And.left)]
    simp only [Network.run,Network.stream,ite_eq_right he,ib buf hw.2 (hb.imp_left And.right)]

theorem Network.stream_run (I J : Input) (k : ℕ) (hw : a.wired = true) :
    let s := a.stream I J k []
    a.run I J k = {s with out := s.out.reverse} := by
  simp only [Network.stream_spec _ _ _ _ hw (.inr rfl),List.append_nil,List.reverse_reverse]

/-- Every emitter pays at least the sum of its output bit lengths,
even for an execution that has not halted yet. -/
theorem Network.output_cost (I J : Input) (k : ℕ) (he : a.emits = true) :
    volume (a.run I J k).out ≤ (a.run I J k).time := by
  induction a with
  | left | right => cases he
  | cpu p a ih =>
    have hp := run_volume (a.run I J k).out.toArray (initialState p) (Nat.le_refl _) k
    simp only [Network.run,runStage,runFor,result,volume,List.map_reverse,List.sum_reverse] at hp ⊢
    omega
  | fork a b ia ib =>
    simp only [Network.emits,Bool.and_eq_true] at he
    simp only [Network.run,volume_append]
    exact (Nat.add_le_add (ia he.1) (ib he.2)).trans (Nat.le_succ _)
  | whenEmpty a b ia ib =>
    simp only [Network.emits,Bool.and_eq_true] at he
    by_cases h : I.size = 0
    · simp only [Network.run,ite_eq_left h]
      exact (ia he.1).trans (Nat.le_add_right ..)
    simp only [Network.run,ite_eq_right h]
    exact (ib he.2).trans (Nat.le_add_right ..)

theorem stage_stable (h : (runStage b I k).ok = true) (hm : (runStage b I k).time ≤ m) :
    runStage b I m = runStage b I k := by
  have hs : (runFor b I k).status = .halted := by
    cases he : (runFor b I k).status <;> simp [runStage,he] at h ⊢
  rw [(Call.of_run hs).observe hm]
  simp [runStage,hs]

theorem Network.stable (h : (a.run I J k).ok = true) (hm : (a.run I J k).time ≤ m) :
    a.run I J m = a.run I J k := by
  induction a with
  | left | right => rfl
  | cpu p a ih =>
    simp only [Network.run,Bool.and_eq_true] at h hm
    have hl := ih h.1 (by omega)
    have hr := stage_stable h.2 (m:=m) (by omega)
    simp only [Network.run,hl,hr]
  | fork a b ia ib =>
    simp only [Network.run,Bool.and_eq_true] at h hm
    have hl := ia h.1 (by omega)
    have hr := ib h.2 (by omega)
    simp only [Network.run,hl,hr]
  | whenEmpty a b ia ib =>
    by_cases he : I.size = 0
    · simp only [Network.run,ite_eq_left he] at h hm ⊢
      rw [ia h (by omega)]
    simp only [Network.run,ite_eq_right he] at h hm ⊢
    rw [ib h (by omega)]

set_option exponentiation.threshold 512

theorem theorem3_stable {p : Cmd} (hp : Kernel p) :
    ∃ (a : Network) (C A : ℕ), a.wired = true ∧ a.emits = true ∧
      ∀ {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
        let I := endpoints X
        let J := Height.input X ε
        let L := inputLength I + inputLength J
        let d := ⌈1/ε⌉₊
        let T := C * 2^(2^(A*d*(d.log2+1))) * (L+1)*((L+1).log2+2)^306
        let r := a.run I J T
        r.ok = true ∧ r.time ≤ T ∧ (∀ k ≥ T, a.run I J k = r) ∧
          ∃ (e : ℤ) (y : Fin n → ℕ) (H : ℝ), r.out = e :: output y ∧
            (∀ i, y i ≤ 64*n^2*d) ∧ X.Approx (1+ε) (fun i => (2:ℝ)^e * y i) H := by
  obtain ⟨a,C,A,hw,ha,hs⟩ := theorem3 hp
  refine ⟨a,C,A,hw,ha,?_⟩
  intro n X ε he h1
  obtain ⟨ho,ht,hv⟩ := hs X he h1
  exact ⟨ho,ht,fun k hk => Network.stable ho (ht.trans hk),hv⟩

end DSA.RAM.Peak.Pipeline.Bank
