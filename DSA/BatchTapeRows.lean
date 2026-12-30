/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeSearch
public import DSA.BoxMachineBatch

@[expose] public section

namespace DSA.Batch.Code
open Machine

/-! A queue label is read only for a small request. A private request
has key (0,index). Other keys use one plus the label and the quotient
of the rank by the batch size. The latter is a binary integer and can
exceed the number of input rows. -/

open Boxing (Item)

abbrev Numbers := ℚ × ℕ × ℕ
abbrev Source := Numbers × List Row × List ℕ
abbrev Key := ℕ × ℕ
abbrev Object := Key × Row
abbrev Record := Object × ℚ

def batch (p : Numbers) := p.1*(1/(p.2.2:ℚ))/(64*p.2.1)
def cutoff (p : Numbers) := p.1 * batch p
def volume (p : Numbers) := (1+p.1) * batch p
def unit (p : Numbers) := p.1 * cutoff p
def degree (p : Numbers) := ⌈(p.2.1:ℚ)*p.2.2/p.1^2⌉₊

def data (s : Source) := s.2.1.zipIdx
def label (s : Source) (i : Item) := s.2.2.getD i.2 0
def tiny (s : Source) (i : Item) := i.1.2.2 ≤ cutoff s.1
instance (s : Source) (i : Item) : Decidable (tiny s i) := by unfold tiny; infer_instance

def before (i j : Item) : Prop :=
  i.1.1 < j.1.1 ∨ (i.1.1 = j.1.1 ∧ i.1.2.1 ≤ j.1.2.1)
instance (i j : Item) : Decidable (before i j) := by unfold before; infer_instance

def fiber (s : Source) (q : ℕ) :=
  (data s).filter fun i => decide (tiny s i ∧ label s i = q)

def line (s : Source) (q : ℕ) :=
  (fiber s q).mergeSort fun i j => decide (before i j)

def width (s : Source) (i : Item) := ⌈batch s.1 / i.1.2.2⌉₊
def rank (s : Source) (i : Item) := (line s (label s i)).idxOf i

def fetch (xs : List Item) (k : ℕ) : Item := (xs.drop k).headD default

def block (xs : List Item) (b j : ℕ) (v : ℚ) : Row :=
  let first := j*b
  let last := first + (min b (xs.length-first) - 1)
  ((fetch xs first).1.1,(fetch xs last).1.2.1,v)

def describe (s : Source) (i : Item) : Record :=
  if tiny s i then
    let q := label s i
    let b := width s i
    let k := rank s i
    (((q+1,k/b),block (line s q) b (k/b) (volume s.1)),(k%b:ℕ) * i.1.2.2)
  else (((0,i.2),i.1),0)

def records (s : Source) := (data s).map (describe s)
def objects (s : Source) := ((records s).map Prod.fst).dedup
def rowsOf (s : Source) := (objects s).map Prod.snd
def answer (s : Source) (pad : ℕ) := sweep (unit s.1) (rowsOf s) pad
def unpack (g : ℚ) (os : List Object) (w : Answer) (r : Record) :=
  read g w (os.idxOf r.1) + r.2

def program (s : Source) (pad : ℕ) :=
  let w := answer s pad
  (height (unit s.1) w, (records s).map (unpack (unit s.1) (objects s) w))

abbrev numbers (p : Params) : Numbers := (p.a,p.Q,p.M)

variable {n : ℕ} (X : Instance (Fin n)) (p : Params) (tag : Fin n → Fin p.Q)

def source : Source := (numbers p,rows X,List.ofFn fun i => (tag i).val)

abbrev raw (i : Fin n) := Boxing.item X Fin.valEmbedding i

theorem data_eq : data (source X p tag) = (List.finRange n).map (raw X) := by
  apply List.ext_getElem (by simp [source,data,rows])
  intro i hi hj
  simp [source,data,rows,raw,Boxing.item]

theorem label_eq (i : Fin n) : label (source X p tag) (raw X i) = (tag i).val := by
  change (List.ofFn fun i => (tag i).val).getD i.val 0 = _
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem tiny_eq (i : Fin n) : tiny (source X p tag) (raw X i) ↔ i ∈ small p X := by
  simp only [small,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem fetch_eq (xs : List Item) (i : Fin xs.length) :
    fetch xs i.val = xs.get i := by
  simp [fetch,List.headD_eq_head?_getD,List.head?_drop]

end DSA.Batch.Code
