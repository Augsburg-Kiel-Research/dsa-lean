/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakMachine
public import DSA.SweepGeometry
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Foundations.Data.List.EraseDupsBy

@[expose] public section

/-!
# Finite tape records for the sweep

Each arrival gives the possible placements of one labeled object and
the objects still to arrive. Each witness keeps the chosen records in
reverse order. The table bound is explicit in the padded input. The
semantic proof shows that on the sweep instances it never truncates the
table. On every other input the same bound controls the machine.
-/
namespace DSA.Machine.SweepTape

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Item := ℕ × Row
/-- Code, eligibility, left cut, right cut and destination.
Zero denotes a private location. Shared locations have positive indices. -/
abbrev Place := ℕ × Bool × ℚ × ℚ × ℕ
abbrev Entry := Item × Place
abbrev Bound := ℕ × ℚ
abbrev Witness := List Entry
abbrev Event := List Entry × List Item
abbrev Table := List Witness
abbrev Limits := ℕ × List Bound
abbrev Input := Limits × List Event

abbrev itemCode := encProd encUnary rowCode
abbrev placeCode := encProd encUnary (encProd encBool (encProd encRat (encProd encRat encUnary)))
abbrev entryCode := encProd itemCode placeCode
abbrev boundCode := encProd encUnary encRat
abbrev witnessCode := encList entryCode
abbrev eventCode := encProd (encList entryCode) (encList itemCode)
abbrev tableCode := encList witnessCode
abbrev limitsCode := encProd encUnary (encList boundCode)
abbrev inputCode := encProd limitsCode (encList eventCode)

def meet (i j : Item) : Bool := decide (i.2.1 < j.2.2.1) && decide (j.2.1 < i.2.2.1)

def alive (t : ℚ) (e : Entry) : Bool :=
  decide (e.1.2.1 ≤ t) && decide (t < e.1.2.2.1)

def fits (e r : Entry) : Bool :=
  decide (e.1.1 = r.1.1) ||
  decide (e.2.2.2.2.1 ≤ r.2.2.2.1) || decide (r.2.2.2.2.1 ≤ e.2.2.2.1) ||
    (!decide (e.2.2.2.2.2 = 0) && decide (e.2.2.2.2.2 = r.2.2.2.2.2))

def charge (b : Bound) (e : Entry) : ℚ :=
  if e.2.2.2.2.2 = b.1 then e.1.2.2.2 else 0

def enough (xs : Witness) (b : Bound) := decide ((xs.map (charge b)).sum ≤ b.2)

def safe (bs : List Bound) (xs : Witness) : Bool :=
  xs.all (fun e => e.2.2.1 && xs.all (fits e)) && bs.all (enough xs)

def feasible (bs : List Bound) (xs : Witness) : Bool :=
  xs.all fun e => safe bs (xs.filter (alive e.1.2.1))

def key (rest : List Item) (xs : Witness) :=
  (xs.filter fun e => rest.any (meet e.1)).map fun e => e.2.1

def extend (bs : List Bound) (cs : List Entry) (xs : Witness) : Table :=
  (cs.map fun c => c :: xs).filter (feasible bs)

def step (lim : Limits) (states : Table) (event : Event) : Table :=
  (Sweep.merge (key event.2) (states.flatMap (extend lim.2 event.1))).take lim.1

def run (x : Input) : Table := x.2.foldl (step x.1) [[]]

set_option maxHeartbeats 800000 in
theorem fits_time : ComputableInPolyTime (fun p : Entry × Entry => fits p.1 p.2)
    (encProd entryCode entryCode) encBool := by
  unfold fits
  fun_prop

theorem meet_time : ComputableInPolyTime (fun p : Item × Item => meet p.1 p.2)
    (encProd itemCode itemCode) encBool := by
  unfold meet itemCode rowCode
  fun_prop

theorem alive_time : ComputableInPolyTime (fun p : ℚ × Entry => alive p.1 p.2)
    (encProd encRat entryCode) encBool := by
  unfold alive entryCode itemCode rowCode
  fun_prop

theorem charge_time : ComputableInPolyTime (fun p : Bound × Entry => charge p.1 p.2)
    (encProd boundCode entryCode) encRat := by
  unfold charge entryCode itemCode rowCode
  fun_prop

theorem enough_time : ComputableInPolyTime (fun p : Witness × Bound => enough p.1 p.2)
    (encProd witnessCode boundCode) encBool := by
  have hs := rat_sum.comp (mapWith charge_time (snd witnessCode boundCode) (fst _ _))
  unfold enough
  fun_prop

theorem safe_time : ComputableInPolyTime (fun p : List Bound × Witness => safe p.1 p.2)
    (encProd (encList boundCode) witnessCode) encBool := by
  have he : ComputableInPolyTime (fun p : Witness × Entry => p.2.2.2.1 && p.1.all (fits p.2))
      (encProd witnessCode entryCode) encBool :=
    bool_and.comp ((snd _ _).snd'.snd'.fst'.prod (allWith fits_time (snd _ _) (fst _ _)))
  exact bool_and.comp ((allWith he (snd _ _) (snd _ _)).prod
    (allWith enough_time (snd _ _) (fst _ _)))

theorem feasible_time : ComputableInPolyTime (fun p : List Bound × Witness => feasible p.1 p.2)
    (encProd (encList boundCode) witnessCode) encBool := by
  have h : ComputableInPolyTime (fun p : (List Bound × Witness) × Entry =>
      safe p.1.1 (p.1.2.filter (alive p.2.1.2.1)))
      (encProd (encProd (encList boundCode) witnessCode) entryCode) encBool := by
    refine safe_time.comp ((fst _ _).fst'.prod (filterWith alive_time ?_ (fst _ _).snd'))
    unfold entryCode itemCode rowCode
    fun_prop
  exact allWith h id' (snd _ _)

theorem key_time : ComputableInPolyTime (fun p : List Item × Witness => key p.1 p.2)
    (encProd (encList itemCode) witnessCode) (encList encUnary) := by
  have hk : ComputableInPolyTime (fun p : List Item × Entry => p.1.any (meet p.2.1))
      (encProd (encList itemCode) entryCode) encBool :=
    anyWith meet_time (snd _ _).fst' (fst _ _)
  exact mapWith (f := fun p : (List Item × Witness) × Entry => p.2.2.1)
    (snd _ _).snd'.fst' id' (filterWith hk (fst _ _) (snd _ _))

theorem extend_time : ComputableInPolyTime
    (fun p : (List Bound × List Entry) × Witness => extend p.1.1 p.1.2 p.2)
    (encProd (encProd (encList boundCode) (encList entryCode)) witnessCode) tableCode :=
  filterWith feasible_time (fst _ _).fst'
    (mapWith (f := fun p : Witness × Entry => p.2 :: p.1)
      (cons' (snd _ _) (fst _ _)) (snd _ _) (fst _ _).snd')

theorem merge_eq {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    Sweep.merge f xs = (xs.reverse.eraseDupsBy (fun a b => decide (f a = f b))).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons,List.eraseDupsBy_eq_foldl,List.foldl_append,List.foldl_cons,
      List.foldl_nil,← List.eraseDupsBy_eq_foldl,Sweep.merge,ih]
    simp only [List.mem_map,List.mem_reverse,List.any_eq_true,decide_eq_true_eq]
    simp [eq_comm,apply_ite]

theorem merge_time : ComputableInPolyTime
    (fun p : List Item × Table => Sweep.merge (key p.1) p.2)
    (encProd (encList itemCode) tableCode) tableCode := by
  let r := fun (p : List Item × Table) (a b : Witness) => decide (key p.1 a = key p.1 b)
  have hc : ComputableInPolyTime (fun p : ((List Item × Table) × Witness) × Witness =>
      r p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd (encList itemCode) tableCode) witnessCode) witnessCode)
      encBool :=
    decide_eq' (key_time.comp ((fst _ _).fst'.fst'.prod (fst _ _).snd'))
      (key_time.comp ((fst _ _).fst'.fst'.prod (snd _ _)))
  have ht := eraseDupsByWithInput (r := r)
    ((listReverse witnessCode).comp (snd _ _)) hc
  exact ((listReverse witnessCode).comp ht).of_enc_eq (fun x => by
    simp only [Function.comp_apply, merge_eq, r])

theorem step_time : ComputableInPolyTime
    (fun p : (Limits × Table) × Event => step p.1.1 p.1.2 p.2)
    (encProd (encProd limitsCode tableCode) eventCode) tableCode :=
  listTakeWithInput (merge_time.comp ((snd _ _).snd'.prod
    (flatMapWith extend_time ((fst _ _).fst'.snd'.prod (snd _ _).fst') (fst _ _).snd')))
    (fst _ _).fst'.fst'

end DSA.Machine.SweepTape
