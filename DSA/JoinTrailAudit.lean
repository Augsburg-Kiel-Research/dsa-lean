/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailTime

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Copies

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime


/-- A record gives the queue, copy height, exponent, both complete
state tables and both exact costs in the common unscaled units. -/
abbrev Event := Job × Caps × Caps × ℚ × ℚ
abbrev eventCode := encProd jobCode (encProd capsCode (encProd capsCode (encProd encRat encRat)))

def event (s : Code.Source) (pad : ℕ) (ts : List Job) : Event :=
  let u := caps s ts
  let v := caps s (ts.drop 1)
  (ts.headD default,u,v,(solve (s,u) pad).1,(solve (s,v) pad).1)

def gain (v : Event) := v.2.2.2.2 - v.2.2.2.1

def flagged (s : Code.Source) (pad : ℕ) (δ : ℚ) (ts : List Job) :=
  ((List.range ts.length).map fun i => event s pad (ts.drop i)).filter
    (fun v => decide (δ < gain v))

def thresholdGain (s : Code.Source) (pad : ℕ) :=
  let l := exponent s.1 (2 * threshold s.1)
  s.1.1 * (solve (s,[]) pad).1 / ((s.1.2.1:ℚ)*l)

def audit (s : Code.Source) (pad : ℕ) := flagged s pad (thresholdGain s pad) (tasks s)

theorem event_time : ComputableInPolyTime
    (fun x : (Code.Source × ℕ) × List Job => event x.1.1 x.1.2 x.2)
    (encProd (encProd Code.sourceCode encUnary) jobsCode) eventCode := by
  have hp := id' (encIn := encProd (encProd Code.sourceCode encUnary) jobsCode)
  have hs := hp.fst'.fst'
  have hu := caps_time.comp (hs.prod hp.snd')
  have hv := caps_time.comp (hs.prod (listDropWithInput hp.snd' (const 1)))
  have ht := (solve_time.comp ((hs.prod hu).prod hp.fst'.snd')).fst'
  have hw := (solve_time.comp ((hs.prod hv).prod hp.fst'.snd')).fst'
  exact (listHeadDWithInput hp.snd' (const default)).prod (hu.prod (hv.prod (ht.prod hw)))

theorem gain_time : ComputableInPolyTime
    (fun x : Code.Source × ℕ => thresholdGain x.1 x.2)
    (encProd Code.sourceCode encUnary) encRat := by
  have hp := id' (encIn := encProd Code.sourceCode encUnary)
  have hs := hp.fst'
  have hd := exponent_time.comp
    (hs.fst'.prod (rat_mul' (const 2) (threshold_time.comp hs.fst')))
  have hu := (solve_time.comp ((hs.prod (const [])).prod hp.snd')).fst'
  exact rat_div' (rat_mul' hs.fst'.fst' hu)
    (rat_mul' (rat_natCast.comp hs.fst'.snd'.fst') (rat_natCast.comp (unary_to_binary.comp hd)))

theorem audit_time : ComputableInPolyTime (fun x : Code.Source × ℕ => audit x.1 x.2)
    (encProd Code.sourceCode encUnary) (encList eventCode) := by
  have hp := id' (encIn := encProd (encProd Code.sourceCode encUnary) encUnary)
  have ht := tasks_time.comp hp.fst'.fst'
  have he := event_time.comp (hp.fst'.prod (listDropWithInput ht hp.snd'))
  have hl := range.comp ((length jobCode).comp (tasks_time.comp (fst Code.sourceCode encUnary)))
  have hv := id' (encIn := encProd encRat eventCode)
  have hh := hv.snd'.snd'.snd'.snd'
  exact filterWith (rat_lt' hv.fst' (rat_sub' hh.snd' hh.fst')) gain_time (mapWith he id' hl)

def parameter (w : Machine.Tape) := bound (Code.sourceDecoder.decode w).1

def packet (w : ℕ × Machine.Tape) := (encList eventCode)
  (audit (Code.sourceDecoder.decode w.2) w.1)

def stream (w : Machine.Tape) := packet (Batch.budget (parameter w),w)

theorem stream_time : Code.SingleCost parameter stream := by
  apply Code.Credit.generate (bound_time.comp Code.sourceDecoder.computableInPolyTime.fst')
  have hp := Code.sourceDecoder.computableInPolyTime.comp (snd encUnary encBits)
  exact (audit_time.comp (hp.prod (fst _ _))).of_enc_eq fun _ => rfl

theorem flagged_cons (s : Code.Source) (pad : ℕ) (δ : ℚ) (t : Job) (ts : List Job) :
    flagged s pad δ (t::ts) =
      let v := event s pad (t::ts)
      if δ < gain v then v :: flagged s pad δ ts else flagged s pad δ ts := by
  simp only [flagged,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
    Function.comp_def,List.drop_succ_cons,List.drop_zero,List.filter_cons,decide_eq_true_eq]

end DSA.Join.BatchPair.SplitCode
