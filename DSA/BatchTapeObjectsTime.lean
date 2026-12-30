/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeRowsTime
public import DSA.BatchTapeSearchTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

@[expose] public section

namespace DSA.Batch.Code
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The two binary fetches locate the actual endpoints. In particular
the cost is polynomial even when one batch is much larger than the
queue length. -/

open Boxing (Item itemCode)

abbrev blockCode := encProd seqCode (encProd encNat (encProd encNat encRat))

theorem block_time : ComputableInPolyTime (fun x : List Item × ℕ × ℕ × ℚ =>
    block x.1 x.2.1 x.2.2.1 x.2.2.2) blockCode rowCode := by
  have hp := id' (encIn := blockCode)
  have hf := binary_mul' hp.snd'.snd'.fst' hp.snd'.fst'
  have hn := unary_to_binary.comp ((length itemCode).comp hp.fst')
  have hw := binary_min' hp.snd'.fst' (binary_sub' hn hf)
  have hl := binary_add' hf (binary_sub' hw (const 1))
  have hi := fetch_time.comp (hp.fst'.prod hf)
  have hj := fetch_time.comp (hp.fst'.prod hl)
  exact hi.fst'.fst'.prod (hj.fst'.snd'.fst'.prod hp.snd'.snd'.snd')

theorem describe_time : ComputableInPolyTime (fun x : Source × Item => describe x.1 x.2)
    queryCode recordCode := by
  have hp := fst sourceCode itemCode
  have hi := snd sourceCode itemCode
  have hj := binary_div.comp (rank_time.prod width_time)
  have hl := line_time.comp (hp.prod label_time)
  have hb := block_time.comp (hl.prod (width_time.prod (hj.prod (volume_time.comp hp.fst'))))
  have hk := (binary_add' label_time (const 1)).prod hj
  have ho := rat_mul' (rat_natCast.comp (binary_mod' rank_time width_time)) hi.fst'.snd'.snd'
  have hd := (const (encOut := encNat) 0).prod (unary_to_binary.comp hi.snd')
  exact tiny_time.ite_decide ((hk.prod hb).prod ho) ((hd.prod hi.fst').prod (const 0))

theorem records_time : ComputableInPolyTime records sourceCode (encList recordCode) :=
  mapWith describe_time id' data_time

theorem objects_time : ComputableInPolyTime objects sourceCode (encList objectCode) :=
  dedup ((ComputableInPolyTime.map (id' (encIn := recordCode)).fst').comp records_time)

theorem rowsOf_time : ComputableInPolyTime rowsOf sourceCode (encList rowCode) :=
  (ComputableInPolyTime.map (id' (encIn := objectCode)).snd').comp objects_time

abbrev paddedCode := encProd sourceCode encUnary

theorem answer_time : ComputableInPolyTime
    (fun p : Source × ℕ => answer p.1 p.2) paddedCode winCode := by
  have hp := fst sourceCode encUnary
  exact sweep_time.comp (((unit_time.comp hp.fst').prod (rowsOf_time.comp hp)).prod (snd _ _))

abbrev unpackCode := encProd (encProd encRat (encProd (encList objectCode) winCode)) recordCode

theorem unpack_time : ComputableInPolyTime (fun p : (ℚ × List Object × Answer) × Record =>
    unpack p.1.1 p.1.2.1 p.1.2.2 p.2) unpackCode encRat := by
  have hp := id' (encIn := unpackCode)
  have hi := idxOfWithInput hp.fst'.snd'.fst' hp.snd'.fst'
  have hw := hp.fst'.fst'.prod hp.fst'.snd'.snd'
  exact rat_add' (read_time.comp (hw.prod hi)) hp.snd'.snd'

abbrev resultCode := encProd encRat outputCode

theorem program_time : ComputableInPolyTime
    (fun p : Source × ℕ => program p.1 p.2) paddedCode resultCode := by
  have hp := fst sourceCode encUnary
  have hg := unit_time.comp hp.fst'
  have hr := hg.prod ((objects_time.comp hp).prod answer_time)
  exact (slot_time.comp (hg.prod answer_time.fst')).prod
    (mapWith unpack_time hr (records_time.comp hp))

end DSA.Batch.Code
