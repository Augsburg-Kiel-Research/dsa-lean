/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeSearch

@[expose] public section

namespace DSA.Batch.Code
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The search takes a unary workspace bound. The cost of this
entire stage is polynomial in the padded input length. -/

open SweepTape (Place placeCode Bundle bundleCode answerCode evaluate_time)

abbrev Input := (ℚ × List Row) × ℕ
abbrev Trial := Input × ℕ
abbrev inputCode := encProd Machine.dataCode encUnary
abbrev trialCode := encProd inputCode encUnary
abbrev lineCode := encList (encProd encUnary encUnary)
abbrev winCode := encProd encUnary lineCode
abbrev packCode := encProd (encProd encRat encUnary) (encProd rowCode encUnary)

theorem slot_time : ComputableInPolyTime (fun x : ℚ × ℕ => slot x.1 x.2)
    (encProd encRat encUnary) encRat :=
  rat_mul' (fst _ _) (rat_natCast.comp (unary_to_binary.comp (snd _ _)))

theorem menu_time : ComputableInPolyTime
    (fun p : ((ℚ × ℕ) × Row) × ℕ => menu p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encProd (encProd (encProd encRat encUnary) rowCode) encUnary) placeCode := by
  have hp := fst (encProd (encProd encRat encUnary) rowCode) encUnary
  have hi := snd (encProd (encProd encRat encUnary) rowCode) encUnary
  have hb := slot_time.comp (hp.fst'.fst'.prod hi)
  have ht := rat_add' hb hp.snd'.snd'.snd'
  have he := rat_le' ht (slot_time.comp hp.fst')
  exact hi.prod (he.prod (hb.prod (ht.prod (const 0))))

theorem pack_time : ComputableInPolyTime
    (fun p : (ℚ × ℕ) × Row × ℕ => pack p.1.1 p.1.2 p.2) packCode bundleCode := by
  have hp := id' (encIn := packCode)
  have hs := range.comp (unary_succ.comp hp.fst'.snd')
  have h := (hp.snd'.snd'.prod hp.snd'.fst').prod (mapWith menu_time
    (hp.fst'.prod hp.snd'.fst') hs)
  apply h.of_enc_eq
  intro x
  simp only [Function.comp_apply,pack]

theorem one_time : ComputableInPolyTime
    (fun p : Trial => one p.1.1.1 p.1.1.2 p.1.2 p.2) trialCode answerCode := by
  have hp := fst inputCode encUnary
  have hr := (zipIdx rowCode).comp hp.fst'.snd'
  have hb := mapWith pack_time (hp.fst'.fst'.prod (snd _ _)) hr
  exact evaluate_time.comp ((hp.snd'.prod (const [])).prod hb)

theorem accepted_time : ComputableInPolyTime
    (fun p : Input => accepted p.1.1 p.1.2 p.2) inputCode (encList encUnary) := by
  have ht := bool_not.comp ((listIsEmpty (encA := lineCode)).comp one_time)
  exact filterWith ht id' (range.comp (unary_succ.comp (snd _ _)))

theorem sweep_time : ComputableInPolyTime
    (fun p : Input => sweep p.1.1 p.1.2 p.2) inputCode winCode := by
  have hc := listHeadDWithInput accepted_time (const 0)
  exact hc.prod (listHeadDWithInput (one_time.comp (id'.prod hc)) (const []))

theorem read_time : ComputableInPolyTime
    (fun p : (ℚ × Answer) × ℕ => read p.1.1 p.1.2 p.2)
    (encProd (encProd encRat winCode) encUnary) encRat := by
  have hp := fst (encProd encRat winCode) encUnary
  have hi := (listLookup_with hp.snd'.snd' (snd _ _)).optionGetDWithInput (const 0)
  exact slot_time.comp (hp.fst'.prod hi)

end DSA.Batch.Code
