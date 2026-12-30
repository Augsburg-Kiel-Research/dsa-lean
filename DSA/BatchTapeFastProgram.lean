/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeFastPadding
public import DSA.JoinProgramTime
public import DSA.FastQueue

@[expose] public section

namespace DSA.Batch.Fast
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The input carries M, ε and the rational requests. The degree
uses the cardinality of the computed label set, with no advice on it.
The first output component is the cost on the normalized instance.
The second component lists addresses on the original instance. -/

open Queue.Global
open Join.BatchPair.Tape (ids ids_time)

abbrev inputCode := encProd encNat dataCode
def parse : Decoder inputCode := Decoder.nat.pair decoder

def input {n : ℕ} (X : Instance (Fin n)) (ε : ℚ) (M : ℕ) :=
  inputCode (M,ε,Machine.rows X)

def parameter (w : Tape) := Rounding.accuracy ((parse.decode w).2.1 / 4)

def source (x : Padding.Data) : Reduction.Source :=
  (x.1,(parse.decode x.2).2.1 / 4,(parse.decode x.2).2.2)

def trial (x : Padding.Data) : Code.Source :=
  let v := parse.decode x.2
  let ys := identify (source x)
  ((v.2.1 / 128,ys.dedup.length,v.1),Reduction.normalizeRows (construct (source x)),ids ys)

def degree (x : Padding.Data) := max x.1 (Code.degree (trial x).1)

def param (w : Tape) := degree (parameter w,w)

def dispatch (x : Padding.Padded) :=
  let r := source x.2
  let z := Code.program (trial x.2) x.1
  Code.resultCode (z.1,restore (r,Reduction.scaleAddresses (Machine.peak (construct r)) z.2))

def machine (w : Tape) := dispatch (Batch.budget (param w),parameter w,w)

theorem parameter_time : ComputableInPolyTime parameter encBits encNat :=
  accuracy_time.comp (rat_div' parse.computableInPolyTime.snd'.fst' (const 4))

theorem source_time : ComputableInPolyTime source Padding.unaryCode Reduction.roundInputCode := by
  have hp := parse.computableInPolyTime.comp (snd encUnary encBits)
  exact (fst _ _).prod ((rat_div' hp.snd'.fst' (const 4)).prod hp.snd'.snd')

theorem trial_time : ComputableInPolyTime trial Padding.unaryCode Code.sourceCode := by
  have hp := parse.computableInPolyTime.comp (snd encUnary encBits)
  have hz := Reduction.normalizeRows_time.comp (construct_time.comp source_time)
  have hy := identify_time.comp source_time
  have hn := unary_to_binary.comp ((length labelCode).comp (dedup hy))
  have h := ((rat_div' hp.snd'.fst' (const 128)).prod (hn.prod hp.fst')).prod
    (hz.prod (ids_time.comp hy))
  apply h.of_enc_eq
  intro x
  simp only [trial,Function.comp_apply]

theorem degree_time : ComputableInPolyTime degree Padding.unaryCode encNat :=
  binary_max' (unary_to_binary.comp (fst encUnary encBits)) (Code.degree_time.comp trial_time.fst')

set_option maxHeartbeats 900000 in
theorem dispatch_time : ComputableInPolyTime dispatch Padding.paddedCode encBits := by
  have hp := id' (encIn := Padding.paddedCode)
  have hs := source_time.comp hp.snd'
  have hg := Code.program_time.comp ((trial_time.comp hp.snd').prod hp.fst')
  have hl := peak_time.comp (construct_time.comp hs)
  have hr := restore_time.comp (hs.prod (Reduction.scaleAddresses_time hl hg.snd'))
  apply (hg.fst'.prod hr).of_enc_eq
  intro x
  simp only [dispatch,Function.comp_apply]
  rfl

theorem machine_time : Code.SingleCost param machine :=
  Padding.generate (g := dispatch) parameter degree (fun _ => le_max_left _ _)
    parameter_time degree_time dispatch_time

theorem source_input {n : ℕ} (X : Instance (Fin n)) (ε : ℚ) (M : ℕ) :
    source (parameter (input X ε M),input X ε M) = Reduction.request X (ε/4) := by
  simp only [source,parameter,input,parse.decode_enc]
  rfl

end DSA.Batch.Fast
