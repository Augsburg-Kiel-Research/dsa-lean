/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueResolveTape
public import DSA.QueueAddress
public import DSA.PeakMachine

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The global polynomial bound is a composition. The number of stages
is polynomial in the actual class count and the unary accuracy. The peak
and all ratios of heights remain in binary. -/

abbrev taskCode := encProd encUnary (encList rowCode)
abbrev typeCode := encProd taskCode encRat
abbrev labelCode := encProd encRat tagCode

theorem data_time : ComputableInPolyTime data taskCode chainCode :=
  (zipIdx rowCode).comp (snd _ _)

theorem classes_time : ComputableInPolyTime classes taskCode timesCode :=
  dedup ((ComputableInPolyTime.map size_time).comp data_time)

theorem steps_time : ComputableInPolyTime steps taskCode encUnary :=
  unary_mul' (unary_mul' (const 64) ((length encRat).comp classes_time)) (fst _ _)

theorem plan_time : ComputableInPolyTime (fun p : Task × ℚ => plan p.1 p.2)
    typeCode planCode :=
  (steps_time.comp (fst _ _)).prod
    (Boxing.floor_time.comp (rat_div' (peak_time.comp (fst _ _).snd') (snd _ _)))

theorem slice_time : ComputableInPolyTime (fun p : Task × ℚ => slice p.1 p.2)
    typeCode chainCode :=
  filterWith (decide_eq' (size_time.comp (snd _ _)) (fst _ _)) (snd _ _) (data_time.comp (fst _ _))

theorem frame_time : ComputableInPolyTime (fun p : Task × ℚ =>
    ((plan p.1 p.2,slice p.1 p.2),steps p.1)) typeCode frameCode :=
  (plan_time.prod slice_time).prod (steps_time.comp (fst _ _))

theorem emit_time : ComputableInPolyTime (fun p : Task × ℚ => emit p.1 p.2)
    typeCode listCode := (listOut_time.comp frame_time).of_enc_eq fun _ => rfl

theorem build_time : ComputableInPolyTime build taskCode listCode :=
  dedup (flatMapWith emit_time id' classes_time)

theorem outputRows_time : ComputableInPolyTime outputRows taskCode (encList rowCode) :=
  (ComputableInPolyTime.map (id' (encIn := outCode)).snd'.fst'.fst').comp build_time

theorem labels_time : ComputableInPolyTime labels taskCode (encList labelCode) := by
  have hp := (id' (encIn := outCode)).snd'
  exact (ComputableInPolyTime.map ((size_time.comp hp.fst').prod hp.snd')).comp build_time

theorem pick_time : ComputableInPolyTime (fun p : Task × Item => pick p.1 p.2)
    (encProd taskCode itemCode) ticketCode := by
  have hi := snd taskCode itemCode
  have hf := frame_time.comp ((fst _ _).prod (size_time.comp hi))
  exact (resolve_time.comp (hf.prod hi)).of_enc_eq fun _ => rfl

theorem cost_time : ComputableInPolyTime (fun p : Task × ℚ => cost p.1 p.2)
    typeCode encRat :=
  rat_mul' (rat_natCast.comp (capacity_time.comp
    (plan_time.prod (steps_time.comp (fst _ _))))) (snd _ _)

theorem preceding_time : ComputableInPolyTime (fun p : Task × ℚ => preceding p.1 p.2)
    typeCode encRat := by
  have ht := rat_lt' (snd encRat encRat) (fst _ _)
  have hc := filterWith ht (snd taskCode encRat) (classes_time.comp (fst _ _))
  exact rat_sum.comp (mapWith cost_time (fst _ _) hc)

end DSA.Queue.Global
