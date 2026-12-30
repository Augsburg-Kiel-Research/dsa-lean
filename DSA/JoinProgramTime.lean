/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRequest

@[expose] public section

/-!
# Cost of the padded composition

The first component supplies a unary time budget. Within that
budget the queue transformation, normalization, numbering,
batch construction and reconstruction all run in polynomial
time. Reading the binary precision uses a capped list lookup.
-/
namespace DSA.Join.BatchPair.Tape
open Batch Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {M : ℕ → ℕ}

theorem ids_time : ComputableInPolyTime ids (encList Queue.Global.labelCode) (encList encNat) := by
  apply mapWithInput id'
  exact unary_to_binary.comp (idxOfWithInput (dedup (fst _ _)) (snd _ _))

theorem numbers_time (hm : Polynomial M) :
    ComputableInPolyTime (numbers M) encUnary Code.numbersCode :=
  ((rat_div' (const 1) (rat_natCast.comp accuracy_poly.time)).prod
    (count_poly.time.prod hm.time)).comp unary_to_binary

set_option maxHeartbeats 1000000 in
theorem batch_time (hm : Polynomial M) :
    ComputableInPolyTime (fun x : ℕ × Reduction.Source => batch M x.1 x.2)
      (encProd encUnary Reduction.roundInputCode) Code.sourceCode := by
  have hs := snd encUnary Reduction.roundInputCode
  have hn := (numbers_time hm).comp (fst encUnary Reduction.roundInputCode)
  have hz := Reduction.normalizeRows_time.comp (Queue.Global.construct_time.comp hs)
  have hi := ids_time.comp (Queue.Global.identify_time.comp hs)
  apply (hn.prod (hz.prod hi)).of_enc_eq
  intro x
  simp only [Function.comp_apply,batch]

abbrev runCode := encProd encUnary (encProd encUnary Machine.dataCode)

set_option maxHeartbeats 1000000 in
theorem run_time (hm : Polynomial M) :
    ComputableInPolyTime (fun x : ℕ × ℕ × Machine.Data => run M x.1 x.2.1 x.2.2)
      runCode outputCode := by
  have hp := id' (encIn := runCode)
  have hs := Queue.Global.prepare_time.comp (hp.fst'.prod hp.snd'.snd')
  have hb := (batch_time hm).comp (hp.fst'.prod hs)
  have hg := Code.program_time.comp (hb.prod hp.snd'.fst')
  have hl := peak_time.comp (Queue.Global.construct_time.comp hs)
  have hr := Queue.Global.restore_time.comp
    (hs.prod (Reduction.scaleAddresses_time hl hg.snd'))
  have hx := hp.snd'.snd'.snd'
  have ht := ComputableInPolyTime.ite ((listIsEmpty (encA := rowCode)).comp hx)
    (const []) (finish_time.comp (hx.prod hr))
  apply ht.of_enc_eq
  intro x
  simp only [Function.comp_apply,run,recover,Queue.Global.prepare]

def capped (x : ℕ × Machine.Tape) := (List.range (x.1+1)).idxOf (precisionOf x.2)

def dispatch (M : ℕ → ℕ) (x : ℕ × Machine.Tape) :=
  outputCode (run M (capped x) x.1 (decoder.decode x.2))

theorem capped_time : ComputableInPolyTime capped (encProd encUnary encBits) encUnary := by
  have hl := (ComputableInPolyTime.map unary_to_binary).comp
    (range.comp (unary_succ.comp (fst encUnary encBits)))
  have ht := idxOfWithInput hl (precision_time.comp (snd _ _))
  apply ht.of_enc_eq
  intro x
  simp [capped,Function.comp_def]

theorem dispatch_time (hm : Polynomial M) :
    ComputableInPolyTime (dispatch M) (encProd encUnary encBits) encBits :=
  ((run_time hm).comp (capped_time.prod
    ((fst _ _).prod (decoder.computableInPolyTime.comp (snd _ _))))).of_enc_eq fun _ => rfl

theorem capped_eq {pad : ℕ} {w : Machine.Tape} (hp : precisionOf w ≤ pad) :
    capped (pad,w) = precisionOf w := by
  let i : Fin (List.range (pad+1)).length := ⟨precisionOf w,by simp; omega⟩
  have hh := List.get_idxOf List.nodup_range i
  simpa [i,capped,List.get_eq_getElem] using hh

end DSA.Join.BatchPair.Tape
