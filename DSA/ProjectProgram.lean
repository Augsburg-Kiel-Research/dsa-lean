/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectSweep
public import DSA.ProjectRead
public import DSA.ProjectPadding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

namespace DSA.Project.Code

/-! The cost of the padded program includes reading the catalog,
running the entire search and expanding one output per input label. -/

open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Source := (ℕ × ℚ) × List Row
abbrev sourceCode := encProd (encProd encNat encRat) (encList rowCode)
abbrev resultCode := encProd encRat outputCode
abbrev paddedCode := encProd sourceCode encUnary

def program (x : Source) (u : ℕ) :=
  let v := (min u x.1.1,x.1.2)
  solve (Raw.τ v) (Raw.g v) x.2 u

abbrev EntryCode := encProd
  (encProd encRat (encProd encRat Batch.Code.winCode)) SweepTape.boundCode

theorem member_time : ComputableInPolyTime
    (fun p : (ℚ × ℚ × Batch.Code.Answer) × SweepTape.Bound =>
      (1+p.1.1)*Batch.Code.read p.1.2.1 p.1.2.2 p.2.1+p.2.2) EntryCode encRat := by
  have hh := id' (encIn := EntryCode)
  exact rat_add' (rat_mul' (rat_add' (const 1) hh.fst'.fst')
    (Batch.Code.read_time.comp (hh.fst'.snd'.prod hh.snd'.fst'))) hh.snd'.snd'

theorem program_time : ComputableInPolyTime
    (fun p : Source × ℕ => program p.1 p.2) paddedCode resultCode := by
  have hh := id' (encIn := paddedCode)
  have v := (binary_min_unary' hh.snd' hh.fst'.fst'.fst').prod hh.fst'.fst'.snd'
  have ht := Raw.tau_time.comp v
  have hg := Raw.g_time.comp v
  have ha := (SweepTape.assemble_time Tiny.solve_time).comp (ht.prod hh.fst'.snd')
  have hw := Batch.Code.sweep_time.comp ((hg.prod ha.fst').prod hh.snd')
  have h := rat_mul' (rat_add' (const 1) ht) (Batch.Code.slot_time.comp (hg.prod hw.fst'))
  exact h.prod (mapWith member_time (ht.prod (hg.prod hw)) ha.snd')

def decoder : Decoder sourceCode := (Decoder.nat.pair Decoder.rat).pair rowDecoder.list

def depthOf (w : Tape) := max 1 (decoder.decode w).1.1
def precision (w : Tape) := max 1 ⌈1/(decoder.decode w).1.2⌉₊
def dispatch (x : ℕ × Tape) := resultCode (program (decoder.decode x.2) x.1)
def machine (A : ℕ) (w : Tape) := dispatch (pad A (depthOf w) (precision w),w)

theorem depth_time : ComputableInPolyTime depthOf encBits encNat :=
  binary_max' (const 1) decoder.computableInPolyTime.fst'.fst'

theorem precision_time : ComputableInPolyTime precision encBits encNat :=
  binary_max' (const 1) (Boxing.ceil_time.comp
    (rat_div' (const 1) decoder.computableInPolyTime.fst'.snd'))

theorem dispatch_time : ComputableInPolyTime dispatch (encProd encUnary encBits) encBits := by
  have hp := decoder.computableInPolyTime.comp (snd encUnary encBits)
  exact (program_time.comp (hp.prod (fst _ _))).of_enc_eq fun _ => rfl

theorem machine_time {A : ℕ} (hA : 0 < A) : Time depthOf precision (machine A) :=
  Credit.generate hA (fun _ => show 1 ≤ max 1 _ from le_max_left _ _)
    (fun _ => show 1 ≤ max 1 _ from le_max_left _ _)
    depth_time precision_time dispatch_time

variable {n : ℕ}

def input (X : Instance (Fin n)) (p : Params) : Tape :=
  sourceCode ((p.q,p.ε),rows X)

theorem depth_input (X : Instance (Fin n)) (p : Params) : depthOf (input X p) = p.q := by
  rw [depthOf,input,decoder.decode_enc]
  exact max_eq_right p.hq

theorem precision_input (X : Instance (Fin n)) (p : Params) :
    precision (input X p) = d p := by
  rw [precision,input,decoder.decode_enc]
  exact max_eq_right (dp p)

theorem machine_input (X : Instance (Fin n)) (p : Params) {A : ℕ} (hA : 0 < A) :
    machine A (input X p) =
      resultCode (solve p.τ p.g (rows X) (pad A p.q (d p))) := by
  rw [machine,depth_input,precision_input,dispatch]
  simp only [input,decoder.decode_enc,program,min_eq_right (q_le_pad p hA),Raw.tau_eq,Raw.g_eq]

def Correct (f : Tape → Tape) : Prop :=
  ∀ {n : ℕ} (X : Instance (Fin n)) (p : Params), X.peak = 1 →
    ∃ (B : ℚ) (z : Fin n → ℚ), f (input X p) = resultCode (B,List.ofFn z) ∧
      X.Fits (fun i => (z i : ℝ)) B ∧
      ∀ {y H}, X.Fits y H → Partition X p y → (B:ℝ) ≤ (1+p.ε)*H

theorem machine_correct {A : ℕ} (hA : 0 < A)
    (hh : ∀ p : Params, needed p ≤ base p ^ (A*p.q)) : Correct (machine A) := by
  intro n X p hp
  obtain ⟨z,he,hf,hb⟩ := solve_spec X p (hh p) hp
  refine ⟨_,z,?_,hf,hb⟩
  rw [machine_input X p hA,← he]

end DSA.Project.Code
