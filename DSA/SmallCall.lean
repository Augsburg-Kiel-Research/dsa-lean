/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallMedian

@[expose] public section

/-!
# Outer traversal on two encoded ledgers

The clipped inheritance step guards the size bound on malformed inputs.
Valid inputs pass the membership and length tests unchanged.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
namespace Walk
open Box.Fine (jobs names)

abbrev Banks := Ledger Item × Ledger Item
abbrev Core := Params × Banks × List Item
abbrev Task := List ℚ × Core
abbrev Answer := Box.Fine.Output Item
def configCode := encProd encUnary encNat
def banksCode := encProd ledgerCode ledgerCode
def coreCode := encProd configCode (encProd banksCode (encList itemCode))
def code := encProd (encList encRat) coreCode
def resultCode := encProd ledgerCode boxesCode

def old (p : Core) := jobs (p.2.1.1 ++ p.2.1.2)
def project (p : Core) : Outer.Core := (p.1,(old p).map (fun i => (i,0)),p.2.2)
def marks (p : Core) := Outer.marks (project p)
def hit (p : Core) := Outer.hit (project p)
def unhit (p : Core) := Outer.unhit (project p)
def live (p : Core) := names (p.2.1.1.filter fun r => Median.atTime (Outer.firstStart p.2.2) r.1)
def slots (p : Core) := Box.Fine.vacant p.1.1 (live p)
def raw (p : Core) := MedianPass.execute ((p.1,marks p,hit p),slots p)
def items (p : Core) := old p ++ p.2.2
def keep (xs : List Item) (r : Item × Item) := decide (r.1 ∈ xs) && decide (r.2 ∈ xs)
def inherited (p : Core) := ((raw p).take (hit p).length).filter (keep (items p))
def branch (p : Core) : Task :=
  (marks p,p.1,(p.2.1.2,p.2.1.1 ++ inherited p),unhit p)

def work (q : Task) : Answer :=
  if q.1.isEmpty then (raw q.2,(Outer.median (project q.2)).2) else ([],[])

def dispatch (q : Task) : List Task :=
  let p := q.2
  let xs := p.2.2
  let test := Outer.sameGap q.1 (Outer.firstStart xs)
  [([],p.1,p.2.1,xs.filter test),(q.1,p.1,p.2.1,xs.filter (fun i => !test i))]

def children (q : Task) : List Task :=
  if q.2.2.2.isEmpty then [] else if q.1.isEmpty then [branch q.2] else dispatch q

def count (q : Task) := 4*q.2.2.2.length+1

def collect (gs : List Answer) : Answer := (gs.flatMap Prod.fst,gs.flatMap Prod.snd)

def execute (q : Task) : Answer := collect (Stack.visit children work count q)


theorem old_time : ComputableInPolyTime old coreCode (encList itemCode) :=
  jobs_time.comp ((listAppend pairCode).comp (id' (encIn := coreCode)).snd'.fst')

theorem project_time : ComputableInPolyTime project coreCode Outer.coreCode := by
  have hp := id' (encIn := coreCode)
  have he := ComputableInPolyTime.map ((id' (encIn := itemCode)).prod (const (encOut := encUnary) 0))
  exact ((unary_to_binary.comp hp.fst'.fst').prod hp.fst'.snd').prod
    ((he.comp old_time).prod hp.snd'.snd')

theorem marks_time : ComputableInPolyTime marks coreCode (encList encRat) :=
  Outer.marks_time.comp project_time

theorem live_time : ComputableInPolyTime live coreCode (encList itemCode) := by
  have hp := id' (encIn := coreCode)
  have ht := Outer.firstStart_time.comp hp.snd'.snd'
  have he := Median.atTime_time.comp ((fst encRat pairCode).prod (snd encRat pairCode).fst')
  exact names_time.comp (filterWith he ht hp.snd'.fst'.fst')

theorem raw_time : ComputableInPolyTime raw coreCode ledgerCode := by
  have hp := id' (encIn := coreCode)
  have hs := vacant_time.comp (hp.fst'.fst'.prod live_time)
  have hh := Outer.split_core_time.fst'.comp project_time
  exact MedianPass.execute_time.comp ((project_time.fst'.prod (marks_time.prod hh)).prod hs)

theorem inherited_time : ComputableInPolyTime inherited coreCode ledgerCode := by
  have hp := id' (encIn := coreCode)
  have ht := (listAppend itemCode).comp (old_time.prod hp.snd'.snd')
  have hh := Outer.split_core_time.fst'.comp project_time
  have hr := listTakeWithInput raw_time ((length itemCode).comp hh)
  have he := snd (encList itemCode) pairCode
  have h := bool_and.comp ((decide_mem (fst _ _) he.fst').prod (decide_mem (fst _ _) he.snd'))
  exact filterWith h ht hr

theorem branch_time : ComputableInPolyTime branch coreCode code := by
  have hp := id' (encIn := coreCode)
  have hb := hp.snd'.fst'
  have hu := Outer.split_core_time.snd'.comp project_time
  have h := hb.snd'.prod ((listAppend pairCode).comp (hb.fst'.prod inherited_time))
  exact marks_time.prod (hp.fst'.prod (h.prod hu))

theorem work_time : ComputableInPolyTime work code resultCode := by
  have h := id' (encIn := code)
  exact ((listIsEmpty (encA := encRat)).comp h.fst').ite
    ((raw_time.prod (Outer.median_time.snd'.comp project_time)).comp h.snd') (const ([],[]))

theorem dispatch_time : ComputableInPolyTime dispatch code (encList code) := by
  have h := id' (encIn := code)
  have hx := h.snd'.snd'.snd'
  have ht := h.fst'.prod (Outer.firstStart_time.comp hx)
  have hl := filterWith Outer.sameGap_time ht hx
  have hr := filterWith (bool_not.comp Outer.sameGap_time) ht hx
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

theorem collect_time : ComputableInPolyTime collect (encList resultCode) resultCode := by
  have h := snd encBool resultCode
  exact (flatMapWith h.fst' (const false) id').prod (flatMapWith h.snd' (const false) id')


end Walk
end DSA.Machine.Boxing.Fine
