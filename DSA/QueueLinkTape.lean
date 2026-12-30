/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueChainTape

@[expose] public section

/-!
# Bit cost of selecting matched demands and suppliers

The denominator Q is binary. The exponent in a dyadic threshold is
the logarithm of the length of an actual chain.
-/

namespace DSA.Queue
open Machine Machine.Boxing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev keyCode := encProd encUnary encNat
abbrev linkCode := encProd keyCode (encProd itemCode itemCode)
abbrev linksCode := encList linkCode
abbrev dataCode := encProd chainCode encNat

theorem bucket_time : ComputableInPolyTime (fun c : Chain => c.length.log2) chainCode encUnary :=
  log_time.comp (unary_to_binary.comp (length itemCode))

theorem pool_time : ComputableInPolyTime (fun p : Table × ℕ => pool p.1 p.2)
    (encProd tableCode encUnary) chainCode := by
  have he : ComputableInPolyTime (fun p : ℕ × Chain => decide (p.2.length.log2 = p.1))
      (encProd encUnary chainCode) encBool := decide_eq' (bucket_time.comp (snd _ _)) (fst _ _)
  exact (Turing.MultiTapeTM.ComputableInPolyTime.flatten itemCode).comp
    (filterWith he (snd _ _) (fst _ _))

theorem shift_time : ComputableInPolyTime (fun p : ℕ × ℕ => shift p.1 p.2)
    (encProd encNat encUnary) encNat :=
  binary_div.comp ((binary_pow' (const 2) (snd _ _)).prod (fst _ _))

theorem skipped_time : ComputableInPolyTime (fun p : ℕ × Chain => skipped p.1 p.2)
    (encProd encNat chainCode) chainCode :=
  take_time (snd _ _) (shift_time.comp ((fst _ _).prod (bucket_time.comp (snd _ _))))

theorem lost_time : ComputableInPolyTime (fun p : Chain × ℕ => lost p.1 p.2)
    dataCode chainCode :=
  flatMapWith skipped_time (snd _ _) (chains_time.comp (fst _ _))

abbrev Annot := (Chain × ℕ × ℕ) × Item × Item
abbrev annotCode := encProd (encProd chainCode keyCode) (encProd itemCode itemCode)

def annotate (p : Annot) : Link :=
  ((p.1.2.1,rank p.1.1 p.2.1 / (p.1.2.2+1)),p.2)

theorem annotate_time : ComputableInPolyTime annotate annotCode linkCode := by
  have h := id' (encIn := annotCode)
  have hr := rank_time.comp (h.fst'.fst'.prod h.snd'.fst')
  have hd := binary_add' h.fst'.snd'.snd' (const 1)
  exact (h.fst'.snd'.fst'.prod (binary_div.comp ((unary_to_binary.comp hr).prod hd))).prod h.snd'

theorem pairs_time : ComputableInPolyTime (fun p : (Table × ℕ) × Chain => pairs p.1.1 p.1.2 p.2)
    (encProd (encProd tableCode encNat) chainCode) linksCode := by
  have h := id' (encIn := encProd (encProd tableCode encNat) chainCode)
  have hb := bucket_time.comp h.snd'
  have hu := pool_time.comp (h.fst'.fst'.prod hb)
  have hs := shift_time.comp (h.fst'.snd'.prod hb)
  have hz := (zip itemCode itemCode).comp (h.snd'.prod (drop_time h.snd' hs))
  exact mapWith annotate_time (hu.prod (hb.prod hs)) hz

theorem links_time : ComputableInPolyTime (fun p : Chain × ℕ => links p.1 p.2)
    dataCode linksCode := by
  have hc := chains_time.comp (fst chainCode encNat)
  exact (flatMapWith pairs_time (hc.prod (snd chainCode encNat)) hc).of_enc_eq fun _ => rfl

end DSA.Queue
