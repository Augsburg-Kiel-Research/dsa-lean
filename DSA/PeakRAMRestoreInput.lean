/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreFraction

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

/-! The address decoder takes a five-word header, the y vector in
nominal ID order and three parallel arrays in original ID order. -/

variable {n B p D i : ℕ} {A : Projection n} {m : Mem} {c : OffsetCode p D A}
    {y : Fin A.m → ℕ}

def records (c : OffsetCode p D A) (y : Fin A.m → ℕ) (i : ℕ) :=
  if i = 0 then n else if i = 1 then A.m else if i = 2 then p else
  if i = 3 then D else if i = 4 then reciprocal D else
  if h : i-5 < A.m then y ⟨_,h⟩ else
  if h : i-(5+A.m) < n then (A.owner ⟨_,h⟩).val else
  if h : i-(5+A.m+n) < n then c.num ⟨_,h⟩ else
  if h : i-(5+A.m+n+n) < n then c.den ⟨_,h⟩ else 0

def data (c : OffsetCode p D A) (y : Fin A.m → ℕ) :=
  Array.ofFn (fun j : Fin (5+A.m+3*n) => records c y j.val)

def input (c : OffsetCode p D A) (y : Fin A.m → ℕ) := encodeInput (data c y)

theorem input_eq (c : OffsetCode p D A) (y : Fin A.m → ℕ) :
    input c y = ([(n:ℤ),↑A.m,↑p,↑D,↑(reciprocal D)] ++
      (output y ++ (output (fun i => (A.owner i).val) ++ (output c.num ++ output c.den)))).toArray := by
  apply Array.ext
  · simp [input,encodeInput,data,output];omega
  intro i hi _
  have hx : i < 5+A.m+3*n := by simpa [input,encodeInput,data] using hi
  simp only [input,encodeInput,data,Array.getElem_map,Array.getElem_ofFn,List.getElem_toArray,
    Int.ofNat_eq_natCast]
  by_cases hj : i < 5
  · have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp [records]
  rw [List.getElem_append_right (by simp;omega),records,ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [List.length_cons,List.length_nil,Nat.zero_add,output]
  split
  next h =>
    rw [List.getElem_append_left (by simp;omega),List.getElem_ofFn]
  next h =>
    rw [List.getElem_append_right (by simp;omega)]
    simp only [List.length_ofFn]
    split
    next h =>
      rw [List.getElem_append_left (by simp;omega),List.getElem_ofFn]
      congr 3
      exact Fin.ext (by dsimp;omega)
    next h =>
      rw [List.getElem_append_right (by simp;omega)]
      simp only [List.length_ofFn]
      split
      next h =>
        rw [List.getElem_append_left (by simp;omega),List.getElem_ofFn]
        congr 2
        exact Fin.ext (by dsimp;omega)
      next h =>
        rw [dite_eq_left (by omega),List.getElem_append_right (by simp;omega)]
        simp only [List.getElem_ofFn,List.length_ofFn]
        congr 2
        exact Fin.ext (by dsimp;omega)

theorem length (c : OffsetCode p D A) (y : Fin A.m → ℕ) :
    (data c y).size = 5+A.m+3*n := by simp [data]

theorem load_eq (hi : i < 5+A.m+3*n) : load (data c y) i = records c y i := by
  simp [load,data,hi]

structure Room (c : OffsetCode p D A) (y : Fin A.m → ℕ) (B : ℕ) : Prop where
  jobs : n ≤ B
  count : A.m ≤ B
  peak : p ≤ B
  degree : D ≤ B
  reciprocal : Restore.reciprocal D ≤ B
  power : (Restore.reciprocal D)^40 ≤ B
  large : 1024 ≤ D
  offsets : c.Fits B
  addresses : ∀ i, y i ≤ B
  result : ∀ i, c.read y i ≤ B

theorem Room.valid (v : Room c y B) : Valid B (data c y) := by
  intro i
  by_cases hi : i < 5+A.m+3*n
  · rw [load_eq hi,records]
    split
    · exact v.jobs
    split
    · exact v.count
    split
    · exact v.peak
    split
    · exact v.degree
    split
    · exact v.reciprocal
    split
    · exact v.addresses _
    split
    · exact (A.owner _).isLt.le.trans v.count
    split
    · exact (v.offsets _).1
    split
    · exact (v.offsets _).2
    exact Nat.zero_le _
  have hn : (data c y).size ≤ i := by rw [length];omega
  simp [load,Array.getElem?_eq_none hn]

def jobs := E.read (.lit 0)
def count := E.read (.lit 1)
def peak := E.read (.lit 2)
def degrees := E.read (.lit 3)
def q := E.read (.lit 4)

theorem jobs_term : Term B (data c y) m jobs n :=
  (lit 0).read (by rw [length];omega) (by rw [load_eq (by omega)];simp [records])
theorem count_term : Term B (data c y) m count A.m :=
  (lit 1).read (by rw [length];omega) (by rw [load_eq (by omega)];simp [records])
theorem peak_term : Term B (data c y) m peak p :=
  (lit 2).read (by rw [length];omega) (by rw [load_eq (by omega)];simp [records])
theorem degrees_term : Term B (data c y) m degrees D :=
  (lit 3).read (by rw [length];omega) (by rw [load_eq (by omega)];simp [records])
theorem q_term : Term B (data c y) m q (reciprocal D) :=
  (lit 4).read (by rw [length];omega) (by rw [load_eq (by omega)];simp [records])

end DSA.RAM.Peak.Restore
