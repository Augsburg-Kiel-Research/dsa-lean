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

/-! The recursion has unary length. A frame records the still
unclassified jobs and its depth. Recompute any requested frame by
iterating the retention filter. At all times only a sublist of
the original class remains. -/

def after (p : Frame) := (next p.1.1)^[p.2] p.1.2

def history (p : Frame) : List Frame :=
  (List.range p.2).map fun i => ((p.1.1,after (p.1,i)),p.2-i-1)

theorem history_succ (P : Plan) (xs : Chain) (n : ℕ) :
    history ((P,xs),n+1) = ((P,xs),n) :: history ((P,next P xs),n) := by
  simp only [history,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    after,Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub]

theorem listOut_eq (P : Plan) (xs : Chain) (n : ℕ) :
    listOut P n xs = (history ((P,xs),n)).flatMap (fun x => level x.1.1 x.1.2 x.2) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [listOut,history_succ,List.flatMap_cons,ih]

theorem after_fold (P : Plan) (xs : Chain) (xs' : List ℕ) :
    xs'.foldl (fun ys _ => next P ys) xs = (next P)^[xs'.length] xs := by
  induction xs' generalizing xs with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons,ih,List.length_cons,Function.iterate_succ_apply]

theorem after_time : ComputableInPolyTime after frameCode chainCode := by
  have he (p : Frame) :
      after p = (List.range p.2).foldl (fun ys _ => next p.1.1 ys) p.1.2 := by
    rw [after_fold,List.length_range]
    rfl
  rw [funext he]
  let inv := fun (p : Frame) (_ : List ℕ) (ys : Chain) => ys.Sublist p.1.2
  have hp := fst classCode encUnary
  have hs := hp.snd'.polyBounded_length
  have hn := next_time.comp (fst classCode encUnary)
  refine (foldlWith_spec (step := fun P : Plan => fun ys _ => next P ys) hp.fst'
    (range.comp (snd _ _)) hp.snd' hn inv (fun _ => List.Sublist.refl _) ?_ hs ?_).1
  · exact fun _ _ _ _ _ hh => (next_sub _ _).trans hh
  exact fun _ _ _ _ hh => length_encList_sublist itemCode hh

theorem history_time : ComputableInPolyTime history frameCode (encList frameCode) := by
  have hp := fst frameCode encUnary
  have hi := snd frameCode encUnary
  have hh := after_time.comp (hp.fst'.prod hi)
  have hn := unary_sub' (unary_sub' hp.snd' hi) (const 1)
  exact mapWith ((hp.fst'.fst'.prod hh).prod hn) id' (range.comp (snd _ _))

theorem listOut_time : ComputableInPolyTime
    (fun p : Frame => listOut p.1.1 p.2 p.1.2) frameCode listCode := by
  apply ((ComputableInPolyTime.flatten outCode).comp
    ((ComputableInPolyTime.map level_time).comp history_time)).of_enc_eq
  intro p
  simp only [Function.comp_apply,listOut_eq,List.flatMap_def]

end DSA.Queue.Layer
