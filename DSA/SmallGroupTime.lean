/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallKeyTime
public import DSA.SmallGroup

@[expose] public section

/-!
# Polynomial-time grouped packing summaries

Each query carries one label and the list of inputs in its class.
There are three fixed levels of loops outside the dyadic carry.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)
open Layers (Result resultCode Problem problem Agrees merge merge_time)

open Box.Fine (index height last pair entry firstKey midKey endKey indices ends part)

abbrev Query := Arg × Item × List Item
abbrev queryCode := encProd argCode (encProd itemCode (encList itemCode))
abbrev innerCode := encProd queryCode encNat
abbrev columnsCode := encProd queryCode (encProd encNat encNat)
abbrev pairCodeIn := encProd innerCode encNat

def choose (key : Arg → Item → ℕ) (p : Query × ℕ) : Query :=
  (p.1.1,p.1.2.1,shard key ((p.1.1,p.2),p.1.2.2))

def one (p : Query × ℕ) : Result :=
  let q := p.1.1.1
  let h := p.1.1.2
  let m := p.2
  result (entry q h m)
    ((q^3,h),radix q (firstKey q m),(choose digit p).2)

def columns (p : Query × ℕ × ℕ) : Result :=
  merge ((indices p.1.1.1 p.2.1 p.2.2).map fun m => one (p.1,m))

def midStep (p : (Query × ℕ) × ℕ) : Result :=
  let a := p.1.1.1
  let d := p.1.2
  let c := p.2
  step (radix a.1 c) (a.1^3) (pair a.1 a.2 d c) p.1.1.2.1
    (columns (choose middle (p.1.1,c),d,c))

def row (p : Query × ℕ) : Result :=
  merge ((Small.interval p.1.1.1).map fun c => midStep (p,c))

def finalStep (p : Query × ℕ) : Result :=
  let a := p.1.1
  let d := p.2
  step (radix a.1 d) (a.1^3) (last a.1 a.2 d) p.1.2.1 (row (choose outer p,d))

def combined (p : Query) : Result :=
  merge ((ends p.1.1).map fun d => finalStep (p,d))

theorem choose_time {key : Arg → Item → ℕ}
    (hk : ComputableInPolyTime (shard key) partCode (encList itemCode)) :
    ComputableInPolyTime (choose key) innerCode queryCode := by
  have hp := id' (encIn := innerCode)
  have ha := hp.fst'.fst'
  have hx := hk.comp ((ha.prod hp.snd').prod hp.fst'.snd'.snd')
  exact ha.prod (hp.fst'.snd'.fst'.prod hx)

theorem one_time : ComputableInPolyTime one innerCode resultCode := by
  have hp := id' (encIn := innerCode)
  have ha := hp.fst'.fst'
  have hq := ha.fst'
  have hm := hp.snd'
  have hb := Small.select_time.fst'.comp (hq.prod hm)
  have hu := entry_time.comp (ha.prod hm)
  have hd := radix_time.comp (hq.prod hb)
  have hs := (cube_time.comp hq).prod ha.snd'
  have ht := result_time.comp (hu.prod (hs.prod (hd.prod (choose_time digit_time).snd')))
  apply ht.of_enc_eq
  intro p
  simp only [Function.comp_apply,one,firstKey]

theorem columns_time : ComputableInPolyTime columns columnsCode resultCode := by
  have hp := id' (encIn := columnsCode)
  have hi := indices_time.comp (hp.fst'.fst'.fst'.prod hp.snd')
  exact merge_time.comp (mapWith one_time hp.fst' hi)

theorem midStep_time : ComputableInPolyTime midStep pairCodeIn resultCode := by
  have hp := id' (encIn := pairCodeIn)
  have ha := hp.fst'.fst'.fst'
  have hq := ha.fst'
  have hd := hp.fst'.snd'
  have hc := hp.snd'
  have hr := radix_time.comp (hq.prod hc)
  have hu := pair_time.comp ((ha.prod hd).prod hc)
  have hj := (choose_time middle_time).comp (hp.fst'.fst'.prod hc)
  have hg := columns_time.comp (hj.prod (hd.prod hc))
  have ht := step_time.comp ((hr.prod (cube_time.comp hq)).prod
    (hu.prod (hp.fst'.fst'.snd'.fst'.prod hg)))
  apply ht.of_enc_eq
  intro p
  simp only [Function.comp_apply,midStep]

theorem row_time : ComputableInPolyTime row innerCode resultCode := by
  have hp := id' (encIn := innerCode)
  exact merge_time.comp (mapWith midStep_time hp (Small.interval_time.comp hp.fst'.fst'.fst'))

theorem finalStep_time : ComputableInPolyTime finalStep innerCode resultCode := by
  have hp := id' (encIn := innerCode)
  have ha := hp.fst'.fst'
  have hq := ha.fst'
  have hd := hp.snd'
  have hr := radix_time.comp (hq.prod hd)
  have hu := last_time.comp (ha.prod hd)
  have hg := row_time.comp ((choose_time outer_time).prod hd)
  have ht := step_time.comp ((hr.prod (cube_time.comp hq)).prod
    (hu.prod (hp.fst'.snd'.fst'.prod hg)))
  apply ht.of_enc_eq
  intro p
  simp only [Function.comp_apply,finalStep]

theorem combined_time : ComputableInPolyTime combined queryCode resultCode := by
  have hp := id' (encIn := queryCode)
  exact merge_time.comp (mapWith finalStep_time hp (ends_time.comp hp.fst'.fst'))

end DSA.Machine.Boxing.Fine
