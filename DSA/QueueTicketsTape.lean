/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueCatalogTape

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The additional row number is binary. Indexing the omissions
uses the input order within a cohort. -/

abbrev ticketCode := encProd listCode encNat

theorem redeem_time : ComputableInPolyTime redeem outCode ticketCode :=
  ((cons outCode).comp (id'.prod (const []))).prod (const 0)

theorem seat_time : ComputableInPolyTime seat encNat ticketCode :=
  (const []).prod id'

theorem partialCount_time : ComputableInPolyTime (fun P => b P - 1) planCode encNat :=
  binary_sub' b_time (const 1)

theorem fee_time : ComputableInPolyTime fee planCode encNat :=
  binary_add' partialCount_time (binary_mul' blocks_time quota_time)

theorem capacity_time : ComputableInPolyTime (fun p : Plan × ℕ => capacity p.1 p.2)
    (encProd planCode encUnary) encNat :=
  binary_add' (binary_mul' (const 2) (r_time.comp (fst _ _)))
    (binary_mul' (unary_to_binary.comp (snd _ _)) (fee_time.comp (fst _ _)))

theorem reserve_time : ComputableInPolyTime (fun p : Plan × ℕ => reserve p.1 p.2)
    (encProd planCode encUnary) encNat :=
  binary_add' capacity_time (partialCount_time.comp (fst _ _))

theorem unpaired_time : ComputableInPolyTime
    (fun p : Query => unpaired p.1.1.1 p.1.1.2 p.1.2 p.2) queryCode encNat := by
  have hp := fst frameCode itemCode
  have hs := reserve_time.comp (hp.fst'.fst'.prod hp.snd')
  have ht := binary_mul' (block_time.comp check_time) (quota_time.comp hp.fst'.fst')
  have hi := idxOfWithInput (omission_time.comp check_time) (snd _ _)
  exact binary_add' hs (binary_add' ht (unary_to_binary.comp hi))

theorem matchesFor_time : ComputableInPolyTime
    (fun p : Class × Item => matchesFor p.1.1 p.1.2 p.2) checkCode linksCode := by
  have ht := decide_eq' (snd itemCode linkCode).snd'.snd' (fst _ _)
  exact filterWith ht (snd _ _) subsetLinks_time

theorem grant_time : ComputableInPolyTime (fun p : Query => grant p.1.1.1 p.1.1.2 p.1.2 p.2)
    queryCode ticketCode := by
  have hi := snd frameCode itemCode
  have hm := matchesFor_time.comp check_time
  have he := listHeadDWithInput hm ((const (0,0)).prod (hi.prod hi))
  exact ((listIsEmpty (encA := linkCode)).comp hm).ite (seat_time.comp unpaired_time)
    (redeem_time.comp (real_time.comp (id'.prod he)))

end DSA.Queue.Layer
