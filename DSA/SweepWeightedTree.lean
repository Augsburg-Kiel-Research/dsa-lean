/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedStep
public import DSA.BoxMachineTrace

@[expose] public section

/-!
# Weighted gap recursion on the machine

The counter records the number of open auxiliary rows. A nonempty mark
list asks for dispatch into the remaining gaps. Every other nonempty
call selects the first remaining start as a progress mark.
-/
namespace DSA.Machine.Tiny.Forest

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Machine.Boxing (Call Item Entry itemCode entryCode callCode split split_time
  contact touched touched_time groupCode)
open DSA.Machine.Boxing.Outer (Answer resultCode firstStart firstStart_time
  sameGap sameGap_time collect collect_time combine collect_add)

abbrev Core := (ℕ × ℚ) × Call
abbrev Task := List ℚ × Core
abbrev paramsCode := encProd encUnary encRat
abbrev coreCode := encProd paramsCode callCode
abbrev code := encProd (encList encRat) coreCode

def points (p : Core) := marks (p.1.2,p.2) (firstStart p.2.2)
def hit (p : Core) := (split (points p) p.2.2).1
def unhit (p : Core) := (split (points p) p.2.2).2

def groups (p : Core) := batches (points p,p.1.2,hit p) (points p)

def residue (p : Core) := (hit p).filter fun i => decide (i ∈ (groups p).1)

def job (p : Core) : ExtensionInput := ((p.1.2^18,touched p.2),p.1.1,residue p)
def table (p : Core) := insertAll (job p)

def work (q : Task) : Answer :=
  if q.1.isEmpty then ((table q.2).2,(groups q.2).2) else ([],[])

def branch (p : Core) : Task :=
  (points p,((table p).1,p.1.2),p.2.1 ++ (table p).2,unhit p)

def dispatch (q : Task) : List Task :=
  let p := q.2
  let xs := p.2.2
  let test := sameGap q.1 (firstStart xs)
  [([],p.1,p.2.1,xs.filter test),(q.1,p.1,p.2.1,xs.filter (fun i => !test i))]

def children (q : Task) : List Task :=
  if q.2.2.2.isEmpty then [] else if q.1.isEmpty then [branch q.2] else dispatch q

def count (q : Task) := 4*q.2.2.2.length+1

def execute (q : Task) : Answer := collect (Boxing.Stack.visit children work count q)

theorem points_time : ComputableInPolyTime points coreCode (encList encRat) := by
  have h := snd paramsCode callCode
  have he := marks_time.comp (((fst _ _).snd'.prod h).prod (firstStart_time.comp h.snd'))
  exact he.of_enc_eq fun _ => rfl

theorem split_core_time :
    ComputableInPolyTime (fun p : Core => split (points p) p.2.2) coreCode
      (encProd (encList itemCode) (encList itemCode)) :=
  split_time.comp (points_time.prod (snd paramsCode callCode).snd')

theorem groups_time : ComputableInPolyTime groups coreCode groupCode := by
  have h := batches_time.comp (points_time.prod ((fst _ _).snd'.prod split_core_time.fst'))
  exact h.of_enc_eq fun _ => rfl

theorem residue_time : ComputableInPolyTime residue coreCode (encList itemCode) := by
  have he : ComputableInPolyTime (fun p : List Item × Item => decide (p.2 ∈ p.1))
      (encProd (encList itemCode) itemCode) encBool := decide_mem (fst _ _) (snd _ _)
  exact filterWith he groups_time.fst' split_core_time.fst'

theorem table_time : ComputableInPolyTime table coreCode stateCode := by
  have hf := fst paramsCode callCode
  have hp := (rat_pow' hf.snd' (const 18)).prod (touched_time.comp (snd _ _))
  have h := insertAll_time.comp (hp.prod (hf.fst'.prod residue_time))
  exact h.of_enc_eq fun _ => rfl

theorem branch_time : ComputableInPolyTime branch coreCode code :=
  points_time.prod ((table_time.fst'.prod (fst _ _).snd').prod
    ((listAppend' (snd _ _).fst' table_time.snd').prod split_core_time.snd'))

theorem work_time : ComputableInPolyTime work code resultCode := by
  have h := id' (encIn := code)
  have he := ((listIsEmpty (encA := encRat)).comp h.fst').ite
    ((table_time.snd'.prod groups_time.snd').comp h.snd') (const ([],[]))
  exact he.of_enc_eq fun _ => rfl

theorem dispatch_time : ComputableInPolyTime dispatch code (encList code) := by
  have h := id' (encIn := code)
  have hx := h.snd'.snd'.snd'
  have ht := h.fst'.prod (firstStart_time.comp hx)
  have hl := filterWith sameGap_time ht hx
  have hr := filterWith (bool_not.comp sameGap_time) ht hx
  have first := (const (encOut := encList encRat) []).prod
    (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod hl))
  have second := h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod hr))
  exact (cons code).comp (first.prod ((cons code).comp (second.prod (const []))))

theorem children_time : ComputableInPolyTime children code (encList code) := by
  have h := id' (encIn := code)
  exact ((listIsEmpty (encA := itemCode)).comp h.snd'.snd'.snd').ite (const [])
    (((listIsEmpty (encA := encRat)).comp h.fst').ite
      ((cons code).comp ((branch_time.comp h.snd').prod (const []))) dispatch_time)

theorem count_time : ComputableInPolyTime count code encUnary :=
  unary_succ.comp (unary_mul.comp ((const 4).prod
    ((length itemCode).comp (id' (encIn := code)).snd'.snd'.snd')))

def Trace (q : Task) (limit : ℕ) (out : Answer) : Prop :=
  ∀ (root : Task) (tail : List Task) (prev : List Answer), ∃ k ≤ limit, ∃ l,
    Boxing.Stack.run children work root k (q::tail,prev) = (tail,prev ++ l) ∧ collect l = out

variable {q a b : Task} {u v : Answer} {k i j : ℕ}

theorem Trace.leaf (h : children q = []) (hk : 1 ≤ k) : Trace q k (work q) := by
  intro root tail prev
  refine ⟨1,hk,[work q],?_,?_⟩
  · rw [Boxing.Stack.run_cons,h]
    rfl
  · simp [collect]

theorem Trace.one (h : children q = [a]) (hu : Trace a i u) (hk : i+1 ≤ k) :
    Trace q k (combine (work q) u) := by
  intro root tail prev
  obtain ⟨n,hn,l,hl,he⟩ := hu root tail (prev ++ [work q])
  refine ⟨n+1,by omega,[work q] ++ l,?_,?_⟩
  · rw [Boxing.Stack.run_cons,h,List.singleton_append,hl,List.append_assoc]
  · rw [collect_add,he]
    simp [collect]

theorem Trace.two (h : children q = [a,b]) (hw : work q = ([],[]))
    (hu : Trace a i u) (hv : Trace b j v) (hk : i+j+1 ≤ k) :
    Trace q k (combine u v) := by
  intro root tail prev
  obtain ⟨m,hm,l,hl,he⟩ := hu root (b::tail) (prev ++ [work q])
  obtain ⟨n,hn,r,hr,hf⟩ := hv root tail ((prev ++ [work q]) ++ l)
  refine ⟨m+n+1,by omega,[work q] ++ (l ++ r),?_,?_⟩
  · rw [Boxing.Stack.run_cons,h,Boxing.Stack.run_add,List.cons_append,List.singleton_append,hl,hr,
      List.append_assoc,List.append_assoc]
  · rw [collect_add,collect_add,he,hf,hw]
    simp [collect,Boxing.Outer.combine]

theorem Trace.execute_eq (h : Trace q k u) (hk : k ≤ count q) : execute q = u := by
  obtain ⟨n,hn,l,hl,he⟩ := h q [] []
  unfold execute Boxing.Stack.visit
  rw [← Nat.add_sub_of_le (hn.trans hk),Boxing.Stack.run_add,hl,Boxing.Stack.run_empty]
  exact he

end DSA.Machine.Tiny.Forest
