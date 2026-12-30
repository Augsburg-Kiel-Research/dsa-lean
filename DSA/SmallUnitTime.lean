/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallTraversal

@[expose] public section

/-!
# Polynomial-time two-ledger unit boxing

The capacity is unary, and the accuracy parameter is binary. The
algorithm agrees exactly on injectively tagged, distinct labels.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)

def inputCode := encProd Walk.configCode (encList itemCode)

def auxiliary (a : Ledger Item) :=
  (Box.Fine.names a).dedup.flatMap (fun i => Holes.split (Box.Fine.cells a i))

def unit (p : StripInput) :=
  let v := Walk.assign p
  auxiliary v.1 ++ v.2

theorem cells_time : ComputableInPolyTime
    (fun p : Ledger Item × Item => Box.Fine.cells p.1 p.2)
    (encProd ledgerCode itemCode) (encList itemCode) := by
  have he := decide_eq' (snd itemCode pairCode).snd' (fst itemCode pairCode)
  exact jobs_time.comp (filterWith he (snd _ _) (fst _ _))

theorem auxiliary_time : ComputableInPolyTime auxiliary ledgerCode boxesCode :=
  flatMapWith (Holes.split_time.comp cells_time) id' (dedup names_time)

theorem unit_time : ComputableInPolyTime unit inputCode boxesCode :=
  (listAppend _).comp ((auxiliary_time.comp Walk.assign_time.fst').prod Walk.assign_time.snd')

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ) {b s : ℕ}

theorem cells_map (a : Ledger ι) (i : ι) :
    Box.Fine.cells (encLedger X tag a) (item X tag i) =
      (Box.Fine.cells a i).map (item X tag) := by
  simp only [Box.Fine.cells,← Walk.job_map,encLedger,List.filter_map,Function.comp_def,
    Prod.map_snd,(Walk.item_inj X tag).eq_iff]

theorem auxiliary_map (a : Ledger ι) : auxiliary (encLedger X tag a) =
    (Box.Fine.auxiliary X a).map (List.map (item X tag)) := by
  simp only [auxiliary,Box.Fine.auxiliary,Walk.name_map,
    List.dedup_map_of_injective (Walk.item_inj X tag),List.flatMap_map,List.map_flatMap,
    cells_map,Holes.split_spec,Box.Fine.split]

theorem unit_spec {xs : List ι} (hb : 0 < b) (hs : 0 < s) (hn : xs.Nodup) :
    unit ((b,s),xs.map (item X tag)) =
      (Box.Fine.unit X b s xs).map (List.map (item X tag)) := by
  simp only [unit,Walk.assign_spec X tag hb hs hn,Walk.answer,auxiliary_map,
    Box.Fine.unit,List.map_append]

end DSA.Machine.Boxing.Fine
