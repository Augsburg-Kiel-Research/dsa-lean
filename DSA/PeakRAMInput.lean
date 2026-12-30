/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMLoad

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Exact.Term

/-! Event records hold positive and negative contributions in separate
words. Header parameters for rounding are D, the reciprocal of the
tiny threshold, and the number of grid levels. Original integer heights
are stored in input order after the chronological scan. -/

structure Header where
  D : ℕ
  tiny : ℕ
  levels : ℕ

variable {n B i : ℕ} (e : Events n) (h : Fin n → ℕ) (a : Header)

def entry (j : ℕ) :=
  if j = 0 then 2*n else
  if j = 1 then n else
  if j = 2 then a.D else
  if j = 3 then a.tiny else
  if j = 4 then a.levels else
  if j < 4*n+5 then
    let x := change e h ((j-5)/2)
    if j%2 = 1 then x.1 else x.2
  else if u : j-(4*n+5) < n then h ⟨_,u⟩ else 0

def data := Array.ofFn (fun j : Fin (5*n+5) => entry e h a j.val)

theorem data_length : (data e h a).size = 5*n+5 := by simp [data]

theorem load_eq (hi : i < 5*n+5) :
    load (data e h a) i = entry e h a i := by simp [load,data,hi]

structure Room (h : Fin n → ℕ) (a : Header) (B : ℕ) : Prop where
  count : 2*n ≤ B
  heights : ∀ i, h i ≤ B
  total : ∑ i, h i ≤ B
  degree : a.D ≤ B
  tiny : a.tiny ≤ B
  levels : a.levels ≤ B

variable {e h a} {m : Mem} {r : ℕ}

theorem Room.valid (v : Room h a B) (e : Events n) : Valid B (data e h a) := by
  intro j
  by_cases hj : j < 5*n+5
  · rw [load_eq _ _ _ hj,entry]
    split
    · exact v.count
    split
    · exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans v.count
    split
    · exact v.degree
    split
    · exact v.tiny
    split
    · exact v.levels
    split
    · dsimp only [change]
      split_ifs <;> first | exact Nat.zero_le _ | exact v.heights _
    split
    · exact v.heights _
    exact Nat.zero_le _
  have hn : (data e h a).size ≤ j := by rw [data_length];omega
  simp [load,Array.getElem?_eq_none hn]

theorem Room.load_bound (v : Room h a B) (e : Events n) (r : ℕ) : Peak.total e h r ≤ B :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans v.total

theorem Room.max_bound (v : Room h a B) (e : Events n) (r : ℕ) :
    maximum e h r ≤ B := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih => exact max_le ih (v.load_bound _ _)

def nEvents := E.read (.lit 0)
def nJobs := E.read (.lit 1)
def degree := E.read (.lit 2)
def threshold := E.read (.lit 3)
def levels := E.read (.lit 4)
def positive := E.read (reg 7*E.lit 2+E.lit 5)
def negative := E.read (reg 7*E.lit 2+E.lit 6)
def height := E.read (nJobs * E.lit 4 + E.lit 5 + reg 7)

theorem n_events : Term B (data e h a) m nEvents (2*n) :=
  (lit 0).read (by rw [data_length];omega)
    (by rw [load_eq _ _ _ (by omega)];simp [entry])

theorem n_jobs : Term B (data e h a) m nJobs n :=
  (lit 1).read (by rw [data_length];omega)
    (by rw [load_eq _ _ _ (by omega)];simp [entry])

theorem degree_term : Term B (data e h a) m degree a.D :=
  (lit 2).read (by rw [data_length];omega)
    (by rw [load_eq _ _ _ (by omega)];simp [entry])

theorem threshold_term : Term B (data e h a) m threshold a.tiny :=
  (lit 3).read (by rw [data_length];omega)
    (by rw [load_eq _ _ _ (by omega)];simp [entry])

theorem levels_term : Term B (data e h a) m levels a.levels :=
  (lit 4).read (by rw [data_length];omega)
    (by rw [load_eq _ _ _ (by omega)];simp [entry])

theorem positive_term (he : m 7 = r) (hr : r < 2*n) :
    Term B (data e h a) m positive (change e h r).1 := by
  refine (((register he).mul (lit 2)).add (lit 5)).read ?_ ?_
  · rw [data_length];omega
  rw [load_eq _ _ _ (by omega),entry]
  simp only [ite_eq_right (by omega : r*2+5 ≠ 0),ite_eq_right (by omega : r*2+5 ≠ 1),
    ite_eq_right (by omega : r*2+5 ≠ 2),ite_eq_right (by omega : r*2+5 ≠ 3),
    ite_eq_right (by omega : r*2+5 ≠ 4),ite_eq_left (by omega : r*2+5 < 4*n+5),
    ite_eq_left (by omega : (r*2+5)%2 = 1),show (r*2+5-5)/2 = r by omega]

theorem negative_term (he : m 7 = r) (hr : r < 2*n) :
    Term B (data e h a) m negative (change e h r).2 := by
  refine (((register he).mul (lit 2)).add (lit 6)).read ?_ ?_
  · rw [data_length];omega
  rw [load_eq _ _ _ (by omega),entry]
  simp only [ite_eq_right (by omega : r*2+6 ≠ 0),ite_eq_right (by omega : r*2+6 ≠ 1),
    ite_eq_right (by omega : r*2+6 ≠ 2),ite_eq_right (by omega : r*2+6 ≠ 3),
    ite_eq_right (by omega : r*2+6 ≠ 4),ite_eq_left (by omega : r*2+6 < 4*n+5),
    ite_eq_right (by omega : (r*2+6)%2 ≠ 1),show (r*2+6-5)/2 = r by omega]

theorem height_term (he : m 7 = r) (hr : r < n) :
    Term B (data e h a) m height (h ⟨r,hr⟩) := by
  refine (((n_jobs.mul (lit 4)).add (lit 5)).add (register he)).read ?_ ?_
  · rw [data_length];omega
  rw [load_eq _ _ _ (by omega),entry]
  simp only [ite_eq_right (by omega : n*4+5+r ≠ 0),ite_eq_right (by omega : n*4+5+r ≠ 1),
    ite_eq_right (by omega : n*4+5+r ≠ 2),ite_eq_right (by omega : n*4+5+r ≠ 3),
    ite_eq_right (by omega : n*4+5+r ≠ 4),ite_eq_right (by omega : ¬ n*4+5+r < 4*n+5),
    show n*4+5+r-(4*n+5) = r by omega,dite_eq_left hr]

end DSA.RAM.Peak
