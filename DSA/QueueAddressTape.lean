/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueOutputTape

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The address decoder uses the exact rational tops and binary
strip indices. It runs in polynomial time also in the supplied
placement's bit length. -/

abbrev Placement := Task × List ℚ
abbrev placementCode := encProd taskCode timesCode
abbrev addressCode := encProd placementCode itemCode

theorem location_time : ComputableInPolyTime
    (fun p : Placement × Out => location p.1.1 p.1.2 p.2)
    (encProd placementCode outCode) encRat := by
  have hp := fst placementCode outCode
  have hi := idxOfWithInput (build_time.comp hp.fst') (snd _ _)
  exact listGetDWithInput hp.snd' hi 0

theorem base_time : ComputableInPolyTime
    (fun p : Placement => base p.1 p.2) placementCode encRat := by
  have hh := size_time.comp (snd placementCode outCode).snd'.fst'
  have ht := mapWith (rat_add' location_time hh) id' (build_time.comp (fst _ _))
  exact rat_listMaxD.comp ((const 0).prod ht)

theorem extra_time : ComputableInPolyTime
    (fun p : (Placement × ℚ) × ℕ => extra p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encProd (encProd placementCode encRat) encNat) encRat := by
  have hp := fst (encProd placementCode encRat) encNat
  have hc := preceding_time.comp (hp.fst'.fst'.prod hp.snd')
  exact rat_add' (rat_add' (base_time.comp hp.fst') hc)
    (rat_mul' (rat_natCast.comp (snd _ _)) hp.snd')

theorem address_time : ComputableInPolyTime
    (fun p : Placement × Item => address p.1.1 p.1.2 p.2) addressCode encRat := by
  have hp := fst placementCode itemCode
  have hi := snd placementCode itemCode
  have ht := pick_time.comp (hp.fst'.prod hi)
  have he := extra_time.comp ((hp.prod (size_time.comp hi)).prod ht.snd')
  have ho := listHeadDWithInput ht.fst' (hi.prod (hi.prod (const (0,0,0,0))))
  have hy := location_time.comp (hp.prod ho)
  have hg := ((listIsEmpty (encA := outCode)).comp ht.fst').ite he hy
  apply hg.of_enc_eq
  intro x
  simp only [Function.comp_apply,address]

theorem recover_time : ComputableInPolyTime
    (fun p : Placement => recover p.1 p.2) placementCode timesCode :=
  mapWith address_time id' (data_time.comp (fst _ _))

end DSA.Queue.Global
