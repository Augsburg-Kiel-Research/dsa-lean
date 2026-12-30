/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueStageTape

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! Computing the ordinary and virtual records for one level.
A label has a unary level and a binary residue code in addition
to its bucket and rank bin. -/

abbrev tagCode := encProd encUnary (encProd encNat keyCode)
abbrev outCode := encProd itemCode (encProd itemCode tagCode)
abbrev listCode := encList outCode
abbrev Frame := Class × ℕ
abbrev frameCode := encProd classCode encUnary
abbrev Query := Frame × Item
abbrev queryCode := encProd frameCode itemCode

theorem check_time : ComputableInPolyTime (fun p : Query => (p.1.1,p.2)) queryCode checkCode :=
  (fst _ _).fst'.prod (snd _ _)

theorem real_time : ComputableInPolyTime (fun p : Query × Link =>
    real p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (encProd queryCode linkCode) outCode := by
  have hp := fst queryCode linkCode
  have he := snd queryCode linkCode
  have hc := check_time.comp hp
  have hj := enlarged_time.comp ((subsetLinks_time.comp hc).prod he)
  have hk := hp.fst'.snd'.prod ((binary_add' (block_time.comp hc) (const 1)).prod he.fst')
  exact he.snd'.fst'.prod (hj.prod hk)

theorem ordinary_time : ComputableInPolyTime
    (fun p : Frame => ordinary p.1.1 p.1.2 p.2) frameCode listCode :=
  flatMapWith (mapWith real_time id' (subsetLinks_time.comp check_time)) id'
    (short_time.comp (fst _ _))

theorem full_time : ComputableInPolyTime (fun p : Item × Item => full p.1 p.2)
    (encProd itemCode itemCode) encBool := by
  unfold full start stop itemCode rowCode
  fun_prop

theorem replica_time : ComputableInPolyTime (fun p : (ℕ × Item) × Item =>
    replica p.1.1 p.1.2 p.2) (encProd (encProd encUnary itemCode) itemCode) outCode := by
  have h := fst (encProd encUnary itemCode) itemCode
  have i := snd (encProd encUnary itemCode) itemCode
  have hc := ((start_time.comp h.snd').prod
    ((stop_time.comp h.snd').prod (size_time.comp i))).prod i.snd'
  exact i.prod (hc.prod (h.fst'.prod (const (0,0,0))))

theorem copies_time : ComputableInPolyTime
    (fun p : Frame => copies p.1.1 p.1.2 p.2) frameCode listCode := by
  have hp := fst frameCode itemCode
  have ha := window_time.comp check_time
  have hf := filterWith full_time ha (lengthy_time.comp hp.fst')
  exact flatMapWith (mapWith replica_time (hp.snd'.prod ha) hf) id' (next_time.comp (fst _ _))

theorem level_time : ComputableInPolyTime
    (fun p : Frame => level p.1.1 p.1.2 p.2) frameCode listCode :=
  (listAppend outCode).comp (ordinary_time.prod copies_time)

end DSA.Queue.Layer
