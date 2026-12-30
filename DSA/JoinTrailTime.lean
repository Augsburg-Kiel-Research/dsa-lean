/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailJobs

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Copies

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime


abbrev jobCode := encProd encNat (encProd encRat encUnary)
abbrev jobsCode := encList jobCode
abbrev pairCode := encProd Code.sourceCode Code.objectCode

theorem queue_time : ComputableInPolyTime
    (fun x : Code.Source × Code.Object => queue x.1 x.2)
    pairCode encNat := by
  have hp := id' (encIn := pairCode)
  have hl := hp.fst'.snd'.snd'
  have hk := hp.snd'.fst'
  have hh := (ComputableInPolyTime.map unary_to_binary).comp
    (range.comp (unary_succ.comp ((length encNat).comp hl)))
  have hi := idxOfWithInput hh hk.snd'
  have he := ite_decide (decide_eq' hk.fst' (const 0))
    (listGetDWithInput hl hi 0) (binary_sub' hk.fst' (const 1))
  apply he.of_enc_eq
  intro x
  simp [queue,Function.comp_def]

theorem stages_time : ComputableInPolyTime
    (fun x : Code.Source × Code.Object => stages x.1 x.2)
    pairCode jobsCode := by
  have hp := id' (encIn := pairCode)
  have hv := hp.fst'.fst'
  have hr := rounded_time.comp (hv.prod hp.snd'.snd')
  have ht := rat_le' hp.snd'.snd'.snd'.snd' (threshold_time.comp hv)
  have hn := ite_decide ht (exponent_time.comp (hv.prod hr)) (const 0)
  have hg := range.comp hn
  have hx := id' (encIn := encProd pairCode encUnary)
  have hd := unary_succ.comp hx.snd'
  exact mapWith ((queue_time.comp hx.fst').prod
    ((rat_div' (hr.comp hx.fst') (rat_pow' (const 2) hd)).prod hd)) hp hg

theorem tasks_time : ComputableInPolyTime tasks Code.sourceCode jobsCode := by
  have ht := dedup (flatMapWith stages_time id' Code.objects_time)
  refine mergeSortWithInput (r := fun (_ : Code.Source) (i j : Job) =>
    i.2.1 ≤ j.2.1) ht ?_ (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison jobCode
  fun_prop

theorem remaining_time : ComputableInPolyTime
    (fun x : List Job × ℕ => remaining x.1 x.2)
    (encProd jobsCode encNat) encUnary := by
  have hp := id' (encIn := encProd encNat jobCode)
  exact (length jobCode).comp
    (filterWith (decide_eq' hp.snd'.fst' hp.fst') (snd _ _) (fst _ _))

theorem caps_time : ComputableInPolyTime
    (fun x : Code.Source × List Job => caps x.1 x.2)
    (encProd Code.sourceCode jobsCode) capsCode := by
  have hp := id' (encIn := encProd (encProd Code.sourceCode jobsCode) Code.objectCode)
  have hq := queue_time.comp (hp.fst'.fst'.prod hp.snd')
  exact mapWith (hp.snd'.fst'.prod (remaining_time.comp (hp.fst'.snd'.prod hq))) id'
    (Code.objects_time.comp (fst _ _))

end DSA.Join.BatchPair.SplitCode
