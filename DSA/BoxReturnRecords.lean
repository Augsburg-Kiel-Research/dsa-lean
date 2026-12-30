/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReturnOrder

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


open Recover (line Job)

theorem line_len (xs : List ℕ) : (line xs).length = xs.length := by
  cases xs <;> simp [line,Recover.tailJobs]

theorem line_at (hi : i < xs.length) :
    (line xs)[i]'(by rw [line_len];exact hi) = (decide (i = 0),xs[i]) := by
  cases xs with
  | nil => simp at hi
  | cons x xs =>
    cases i <;> simp [line,Recover.tailJobs]

theorem field_at {js : List Job} (l r f : ℕ → ℕ) (hi : i < js.length) (hj : j < 5) :
    (Recover.payload l r f js)[5*i+j]'(by rw [Recover.payload_length];omega) =
    if j = 0 then js[i].1.toNat else if j = 1 then js[i].2 else if j = 2 then l js[i].2
    else if j = 3 then r js[i].2 else f js[i].2 := by
  induction js generalizing i with
  | nil => simp at hi
  | cons z js ih =>
    cases i with
    | zero =>
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
    | succ i =>
      have hi' : i < js.length := by simpa using hi
      have hh := ih hi'
      have ee : Recover.payload l r f (z::js) = z.1.toNat :: z.2 :: l z.2 :: r z.2 :: f z.2 ::
          Recover.payload l r f js := rfl
      simpa only [ee,show 5*(i+1)+j = 5*i+j+1+1+1+1+1 by omega,List.getElem_cons_succ] using hh

def records (l r f : ℕ → ℕ) (xs is : List ℕ) :=
  Recover.payload l r f (line (is.map (item xs)))

theorem records_len (l r f : ℕ → ℕ) (xs is : List ℕ) :
    (records l r f xs is).length = 5*is.length := by
  rw [records,Recover.payload_length,line_len,List.length_map]

theorem records_at (hi : i < (records l r f xs is).length) (hh : i/5 < is.length) :
    let j := i%5
    let x := item xs is[i/5]
    (records l r f xs is)[i] =
    if j = 0 then (if i/5 = 0 then 1 else 0) else if j = 1 then x else
    if j = 2 then l x else if j = 3 then r x else f x := by
  have he : i/5 < (is.map (item xs)).length := by simpa
  have hu := field_at (js:=line (is.map (item xs))) l r f
    (by rw [line_len];exact he) (show i%5 < 5 by omega)
  rw [line_at he,List.getElem_map] at hu
  simp only [show 5*(i/5)+i%5 = i by omega] at hu
  by_cases h : i/5 = 0 <;> simpa [records,h] using hu

end DSA.RAM.UnitHeap.Recovery
