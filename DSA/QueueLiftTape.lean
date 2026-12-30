/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueTicketsTape

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The patch operation tests a ticket against the actual colors
used in a frame. Large unused capacities are not enumerated. -/

theorem partials_time : ComputableInPolyTime
    (fun p : Class × Item => partials (lengthy p.1.1 p.1.2) p.2)
    checkCode chainCode := by
  have hh : ComputableInPolyTime (fun p : Item × Item =>
      decide (Touch p.2 p.1 ∧ (start p.1 < start p.2 ∨ stop p.2 < stop p.1)))
      (encProd itemCode itemCode) encBool := by
    unfold Touch start stop itemCode rowCode
    fun_prop
  exact filterWith hh (snd _ _) (lengthy_time.comp (fst _ _))

theorem offset_time : ComputableInPolyTime (fun p : Query × Item =>
    offset p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd queryCode itemCode) encNat := by
  have hp := fst queryCode itemCode
  have hc := capacity_time.comp (hp.fst'.fst'.fst'.prod hp.fst'.snd')
  have hi := idxOfWithInput (partials_time.comp (check_time.comp hp)) (snd _ _)
  exact binary_add' hc (unary_to_binary.comp hi)

theorem patch_time : ComputableInPolyTime (fun p : Query × Item =>
    patch p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encProd queryCode itemCode) ticketCode := by
  have hp := fst queryCode itemCode
  have hi := snd queryCode itemCode
  have hc := replica_time.comp ((hp.fst'.snd'.prod hp.snd').prod hi)
  exact (full_time.comp (hp.snd'.prod hi)).ite (redeem_time.comp hc) (seat_time.comp offset_time)

theorem isSeat_time : ComputableInPolyTime (fun p : Ticket × ℕ => isSeat p.1 p.2)
    (encProd ticketCode encNat) encBool := by
  have hp := fst ticketCode encNat
  exact bool_and' ((listIsEmpty (encA := outCode)).comp hp.fst')
    (decide_eq' hp.snd' (snd _ _))

abbrev adjustCode := encProd queryCode ticketCode

theorem hitsSeat_time : ComputableInPolyTime (fun p : Query × Ticket =>
    hitsSeat p.1.1.1.1 p.1.1.1.2 p.1.2 p.2) adjustCode chainCode := by
  have ht : ComputableInPolyTime (fun p : Item × Item => decide (Touch p.1 p.2))
      (encProd itemCode itemCode) encBool := by
    unfold Touch start stop itemCode rowCode
    fun_prop
  have hp := fst adjustCode itemCode
  have hi := snd adjustCode itemCode
  have hh := ht.comp (hi.prod hp.fst'.snd')
  have hc := paint_time.comp (hp.fst'.fst'.fst'.prod hi)
  have he := isSeat_time.comp (hp.snd'.prod hc)
  exact filterWith (bool_and' hh he) id' (lengthy_time.comp (fst _ _).fst'.fst')

theorem adjust_time : ComputableInPolyTime (fun p : Query × Ticket =>
    adjust p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) adjustCode ticketCode := by
  have hp := fst queryCode ticketCode
  have hh := listHeadDWithInput hitsSeat_time hp.snd'
  have hg := ((listIsEmpty (encA := itemCode)).comp hitsSeat_time).ite (snd queryCode ticketCode)
    (patch_time.comp (hp.prod hh))
  apply hg.of_enc_eq
  intro x
  simp only [Function.comp_apply,adjust]

theorem issue_time : ComputableInPolyTime (fun p : Query × Ticket =>
    issue p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) adjustCode ticketCode := by
  have hp := fst queryCode ticketCode
  have hh := check_time.comp hp
  have hw := window_time.comp hh
  have hl := decide_mem (lengthy_time.comp hp.fst'.fst') hp.snd'
  have hs := decide_mem (short_time.comp hp.fst'.fst') hp.snd'
  have he := adjust_time.comp ((hp.fst'.prod hw).prod (snd _ _))
  have hg := hl.ite_decide (seat_time.comp (paint_time.comp hh))
    (hs.ite_decide (grant_time.comp hp) he)
  apply hg.of_enc_eq
  intro x
  simp only [Function.comp_apply,issue]

end DSA.Queue.Layer
