/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueLiftTape
public import DSA.QueueHistory

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The recovery fold runs backwards along the frame history.
For a fixed query every possible intermediate ticket is either the
initial one or belongs to the explicit candidate list of some frame.
This proves the bit bound even for malformed inputs. -/

def candidates (q : Query) : List Ticket :=
  let P := q.1.1.1
  let xs := q.1.1.2
  let n := q.1.2
  let i := q.2
  seat (paint P xs i) :: grant P xs n i ::
    (lengthy P xs).map (patch P xs n (window P xs i))

def options (q : Query) :=
  seat 0 :: (history q.1).reverse.flatMap fun p => candidates (p,q.2)

def restoreStep (i : Item) (t : Ticket) (p : Frame) := issue p.1.1 p.1.2 p.2 i t

theorem candidates_mem (i : Item) (t : Ticket) (p : Frame) :
    restoreStep i t p = t ∨ restoreStep i t p ∈ candidates (p,i) := by
  unfold restoreStep issue candidates
  dsimp only
  split
  · exact Or.inr (List.mem_cons_self ..)
  split
  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold adjust
  dsimp only
  split
  · exact Or.inl rfl
  next he =>
    have hh := head_mem (window p.1.1 p.1.2 i) he
    exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_filter.mp hh).1)))

theorem candidates_time : ComputableInPolyTime candidates queryCode (encList ticketCode) := by
  have hp := fst frameCode itemCode
  have hl := seat_time.comp (paint_time.comp check_time)
  have hw := window_time.comp check_time
  have hh := mapWith patch_time (hp.prod hw) (lengthy_time.comp hp.fst')
  exact (cons ticketCode).comp (hl.prod ((cons ticketCode).comp (grant_time.prod hh)))

theorem options_time : ComputableInPolyTime options queryCode (encList ticketCode) := by
  have hp := fst frameCode itemCode
  have hf := candidates_time.comp ((snd itemCode frameCode).prod (fst _ _))
  have hl := flatMapWith hf (snd _ _) ((listReverse _).comp (history_time.comp hp))
  exact (cons ticketCode).comp ((const (seat 0)).prod hl)

theorem restoreStep_time : ComputableInPolyTime
    (fun p : (Item × Ticket) × Frame => restoreStep p.1.1 p.1.2 p.2)
    (encProd (encProd itemCode ticketCode) frameCode) ticketCode := by
  have hp := fst (encProd itemCode ticketCode) frameCode
  have hs := issue_time.comp (((snd _ _).prod hp.fst').prod hp.snd')
  apply hs.of_enc_eq
  intro x
  simp only [Function.comp_apply,restoreStep]

theorem resolve_history (P : Plan) (n : ℕ) (xs : Chain) (i : Item) :
    resolve P n xs i = (history ((P,xs),n)).reverse.foldl (restoreStep i) (seat 0) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [resolve,history_succ,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,← ih]
    rfl

theorem resolve_time : ComputableInPolyTime (fun q : Query =>
    resolve q.1.1.1 q.1.2 q.1.1.2 q.2) queryCode ticketCode := by
  have he (q : Query) : resolve q.1.1.1 q.1.2 q.1.1.2 q.2 =
      (history q.1).reverse.foldl (restoreStep q.2) (seat 0) := resolve_history ..
  rw [funext he]
  let inv := fun (q : Query) (_ : List Frame) (t : Ticket) => t ∈ options q
  have hl := (listReverse _).comp (history_time.comp (fst frameCode itemCode))
  refine (foldlWith_spec (step := restoreStep) (snd _ _) hl (const (seat 0)) restoreStep_time
    inv (fun _ => List.mem_cons_self ..) ?_ options_time.polyBounded_length ?_).1
  · intro q done t p hs h
    rcases candidates_mem q.2 t p with he | hm
    · rw [he]
      exact h
    have hu := hs.subset (show p ∈ done ++ [p] by simp)
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hu,hm⟩)
  exact fun _ _ _ _ hm => length_le_encList_of_mem _ hm

end DSA.Queue.Layer
