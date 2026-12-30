/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallMerge
public import DSA.SmallKeys
public import DSA.SmallDenominatorTime

@[expose] public section

/-!
# Computing the grouping keys and capacities

The order q is unary. Block numbers, denominators and the accuracy p
use binary encodings. Each grouping capacity is at most 4q³.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)

open Box.Fine (index height last pair entry firstKey midKey endKey indices ends part)

abbrev Arg := ℕ × ℚ
abbrev argCode := encProd encUnary encRat
abbrev keyCode := encProd argCode encNat
abbrev pairArg := encProd keyCode encNat
abbrev digitsCode := encProd argCode itemCode

def radix (q b : ℕ) := min (4*q^3) b

theorem cube_time : ComputableInPolyTime (fun q : ℕ => q^3) encUnary encNat :=
  binary_pow' unary_to_binary (const 3)

theorem bound_time : ComputableInPolyTime (fun q : ℕ => 4*q^3) encUnary encUnary := by
  have hh := unary_mul' (const 4) (unary_mul' (unary_mul' (id' (encIn := encUnary)) id') id')
  apply hh.of_enc_eq
  intro q
  simp only [pow_succ,pow_zero,one_mul]

theorem radix_time : ComputableInPolyTime (fun p : ℕ × ℕ => radix p.1 p.2)
    Small.queryCode encUnary :=
  binary_min_unary' (bound_time.comp (fst _ _)) (snd _ _)

theorem height_time : ComputableInPolyTime (fun p : Arg => height p.1 p.2) argCode encRat :=
  block_time.comp ((binary_pow' (unary_to_binary.comp (fst _ _)) (const 4)).prod (snd _ _))

theorem last_time : ComputableInPolyTime (fun p : Arg × ℕ => last p.1.1 p.1.2 p.2)
    keyCode encRat :=
  rat_div' (height_time.comp (fst _ _)) (rat_natCast.comp (snd _ _))

theorem pair_time : ComputableInPolyTime (fun p : (Arg × ℕ) × ℕ => pair p.1.1.1 p.1.1.2 p.1.2 p.2)
    pairArg encRat :=
  rat_div' (last_time.comp (fst _ _)) (rat_natCast.comp (snd _ _))

theorem entry_time : ComputableInPolyTime (fun p : Arg × ℕ => entry p.1.1 p.1.2 p.2)
    keyCode encRat :=
  rat_div' (height_time.comp (fst _ _)) (rat_natCast.comp
    (Small.denominator_time.comp ((fst _ _).fst'.prod (snd _ _))))

theorem index_time : ComputableInPolyTime (fun p : Arg × Item => index p.1.1 p.1.2 p.2.1.2.2)
    digitsCode encNat := by
  have hp := id' (encIn := digitsCode)
  have hc := cube_time.comp hp.fst'.fst'
  exact binary_sub' (denominator_time.comp
    ((hc.prod hp.fst'.snd').prod hp.snd'.fst'.snd'.snd')) (const 1)

theorem ends_time : ComputableInPolyTime ends encUnary (encList encNat) :=
  (cons encNat).comp ((const 1).prod Small.interval_time)

abbrev idsCode := encProd encUnary (encProd encNat encNat)

theorem indices_time : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => indices p.1 p.2.1 p.2.2)
    idsCode (encList encNat) := by
  have hp := fst idsCode encNat
  have hm := snd idsCode encNat
  have hq := cube_time.comp hp.fst'
  have hl := binary_le' (binary_sub' (binary_mul' (const 2) hq) (const 1)) hm
  have hu := binary_le' hm (binary_sub' (binary_mul' (const 4) hq) (const 2))
  have hs := Small.select_time.comp (hp.fst'.prod hm)
  have hd := decide_eq' hs.snd'.snd' hp.snd'.fst'
  have hc := decide_eq' hs.snd'.fst' hp.snd'.snd'
  have hf := bool_and.comp (hl.prod (bool_and.comp (hu.prod (bool_and.comp (hd.prod hc)))))
  have hr := range.comp (bound_time.comp (fst encUnary (encProd encNat encNat)))
  have hb := (ComputableInPolyTime.map unary_to_binary).comp hr
  apply (filterWith hf id' hb).of_enc_eq
  intro p
  simp [indices,midKey,endKey]

abbrev partCode := encProd keyCode (encList itemCode)

def shard (key : Arg → Item → ℕ) (p : (Arg × ℕ) × List Item) :=
  part p.2 (key p.1.1) p.1.2

theorem shard_time {key : Arg → Item → ℕ}
    (hk : ComputableInPolyTime (fun p : Arg × Item => key p.1 p.2) digitsCode encNat) :
    ComputableInPolyTime (shard key) partCode (encList itemCode) := by
  have hp := fst keyCode itemCode
  have hf := decide_eq' (hk.comp (hp.fst'.prod (snd _ _))) hp.snd'
  exact filterWith hf (fst _ _) (snd _ _)

def digit (a : Arg) (x : Item) := index a.1 a.2 x.1.2.2
def middle (a : Arg) (x : Item) := midKey a.1 (digit a x)
def outer (a : Arg) (x : Item) := endKey a.1 (digit a x)

theorem digit_time : ComputableInPolyTime (shard digit) partCode (encList itemCode) :=
  shard_time index_time

theorem middle_time : ComputableInPolyTime (shard middle) partCode (encList itemCode) :=
  shard_time (Small.select_time.snd'.fst'.comp ((fst _ _).fst'.prod index_time))

theorem outer_time : ComputableInPolyTime (shard outer) partCode (encList itemCode) :=
  shard_time (Small.select_time.snd'.snd'.comp ((fst _ _).fst'.prod index_time))

end DSA.Machine.Boxing.Fine
