/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplitCode

@[expose] public section

/-!
# Compiling the replicated sweep

The exponent table uses unary exponents. The number of copies
is computed in binary, then looked up in a padded range to
control the replicated list on arbitrary input tapes.
-/
namespace DSA.Join.BatchPair.SplitCode
open Batch Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev keyCode := encProd encNat encNat
abbrev capsCode := encList (encProd keyCode encUnary)
abbrev requestCode := encProd Code.sourceCode capsCode
abbrev slotCode := encProd Code.numbersCode (encProd capsCode encUnary)
abbrev duplicateCode := encProd slotCode Code.objectCode

theorem clog_time : ComputableInPolyTime (Nat.clog 2) encNat encUnary := by
  rw [funext clog]
  exact ite_decide (binary_le' id' (const 1)) (const 0)
    (unary_succ.comp (Boxing.log_time.comp (binary_sub' id' (const 1))))

theorem threshold_time : ComputableInPolyTime threshold Code.numbersCode encRat :=
  rat_div' (rat_mul' (const 2)
    (rat_div' (const 1) (rat_natCast.comp (snd _ _).snd'))) (fst _ _)

theorem lambda_time : ComputableInPolyTime lambda Code.numbersCode encRat :=
  rat_div' Code.cutoff_time (const 2)

theorem exponent_time : ComputableInPolyTime (fun x : Code.Numbers × ℚ => exponent x.1 x.2)
    (encProd Code.numbersCode encRat) encUnary :=
  clog_time.comp (Boxing.ceil_time.comp
    (rat_div' (snd _ _) (lambda_time.comp (fst _ _))))

theorem grid_time : ComputableInPolyTime grid Code.numbersCode encRat :=
  rat_div' Code.unit_time (rat_pow' (const 2)
    (exponent_time.comp (id'.prod (rat_mul' (const 2) threshold_time))))

theorem rounded_time : ComputableInPolyTime (fun x : Code.Numbers × Row => rounded x.1 x.2)
    (encProd Code.numbersCode rowCode) encRat := by
  have hg := Code.unit_time.comp (fst Code.numbersCode rowCode)
  exact rat_mul' hg (rat_natCast.comp (Boxing.ceil_time.comp
    (rat_div' (snd _ _).snd'.snd' hg)))

theorem copies_time : ComputableInPolyTime
    (fun x : (Code.Numbers × Caps × ℕ) × Code.Object =>
      copies x.1.1 x.1.2.1 x.2) duplicateCode encNat := by
  have hp := id' (encIn := duplicateCode)
  have hv := hp.fst'.fst'
  have hb := hp.snd'
  have hr := rounded_time.comp (hv.prod hb.snd')
  have ht := rat_le' hb.snd'.snd'.snd' (threshold_time.comp hv)
  have hn := ite_decide ht (exponent_time.comp (hv.prod hr)) (const 0)
  have hl := listLookup_with hp.fst'.snd'.fst' hb.fst'
  exact binary_pow' (const 2) (hl.optionGetDWithInput hn)

theorem duplicate_time : ComputableInPolyTime
    (fun x : (Code.Numbers × Caps × ℕ) × Code.Object =>
      duplicate x.1.1 x.1.2.1 x.1.2.2 x.2) duplicateCode (encList rowCode) := by
  have hp := id' (encIn := duplicateCode)
  have hl := (ComputableInPolyTime.map unary_to_binary).comp
    (range.comp (unary_succ.comp hp.fst'.snd'.snd'))
  have hk := idxOfWithInput hl copies_time
  have hg := rounded_time.comp (hp.fst'.fst'.prod hp.snd'.snd')
  have hh := rat_div' hg (rat_natCast.comp copies_time)
  apply (replicate hk (hp.snd'.snd'.fst'.prod (hp.snd'.snd'.snd'.fst'.prod hh))).of_enc_eq
  intro x
  simp [Function.comp_def,duplicate,rowCode]

theorem table_time : ComputableInPolyTime
    (fun x : Request × ℕ => table x.1 x.2)
    (encProd requestCode encUnary) (encList rowCode) := by
  have hs := fst requestCode encUnary
  exact flatMapWith duplicate_time (hs.fst'.fst'.prod (hs.snd'.prod (snd _ _)))
    (Code.objects_time.comp hs.fst')

theorem solve_time : ComputableInPolyTime (fun x : Request × ℕ => solve x.1 x.2)
    (encProd requestCode encUnary) Code.resultCode := by
  have hs := fst requestCode encUnary
  have hg := grid_time.comp hs.fst'.fst'
  have hw := Code.sweep_time.comp ((hg.prod table_time).prod (snd _ _))
  have hl := range.comp ((length rowCode).comp table_time)
  exact (Code.slot_time.comp (hg.prod hw.fst')).prod (mapWith Code.read_time (hg.prod hw) hl)

theorem bound_time : ComputableInPolyTime bound Code.numbersCode encNat := by
  have hp := id' (encIn := Code.numbersCode)
  have ha := Boxing.ceil_time.comp (rat_div' (const 1) hp.fst')
  have hs := binary_mul' (binary_mul' hp.snd'.fst' hp.snd'.snd') (binary_pow' ha (const 2))
  have hr := binary_mul' (binary_mul' (const 128) hp.snd'.fst') (binary_pow' ha (const 3))
  exact binary_mul' (binary_mul' (const 256) (binary_pow' hs (const 2)))
    (binary_mul' (const 8) hr)

end DSA.Join.BatchPair.SplitCode
