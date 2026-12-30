/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreInput

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

variable {n B p D i : ℕ} {A : Projection n} {m : Mem} {c : OffsetCode p D A}
    {y : Fin A.m → ℕ}

def ids := E.lit 5 + count
def idAt := E.read (ids + reg 7)
def packed := E.read (E.lit 5 + idAt)
def numerator := E.read (ids + jobs + reg 7)
def denominator := E.read (ids + jobs + jobs + reg 7)
def factor := degrees * reg 12 * reg 13
def bottomAt := (peak * factor * numerator / denominator +
    peak * (reg 12 + E.lit 1) * packed) / factor

theorem packed_term (he : m 7 = i) (hi : i < n) :
    Term B (data c y) m packed (y (A.owner ⟨i,hi⟩)) := by
  have hh : Term B (data c y) m idAt (A.owner ⟨i,hi⟩).val := by
    refine (((lit 5).add count_term).add (register he)).read (by rw [length];omega) ?_
    rw [load_eq (by omega),records,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      dite_eq_right (by omega),Nat.add_sub_cancel_left,dite_eq_left hi]
  have hx := (A.owner ⟨i,hi⟩).isLt
  refine ((lit 5).add hh).read (by rw [length];omega) ?_
  rw [load_eq (by omega),records,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel_left,dite_eq_left hx]

theorem num_term (he : m 7 = i) (hi : i < n) : Term B (data c y) m numerator (c.num ⟨i,hi⟩) := by
  refine ((((lit 5).add count_term).add jobs_term).add (register he)).read (by rw [length];omega) ?_
  rw [load_eq (by omega),records,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    dite_eq_right (by omega),dite_eq_right (by omega),Nat.add_sub_cancel_left,dite_eq_left hi]

theorem den_term (he : m 7 = i) (hi : i < n) :
    Term B (data c y) m denominator (c.den ⟨i,hi⟩) := by
  refine (((((lit 5).add count_term).add jobs_term).add jobs_term).add (register he)).read
    (by rw [length];omega) ?_
  rw [load_eq (by omega),records,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    dite_eq_right (by omega),dite_eq_right (by omega),dite_eq_right (by omega),
    Nat.add_sub_cancel_left,dite_eq_left hi]

def Config (D : ℕ) (m : Mem) := m 12 = reciprocal D ∧ m 13 = (reciprocal D)^40

theorem bottom_term (he : m 7 = i) (hi : i < n) (h : Config D m) (hd : 1024 ≤ D) :
    Term B (data c y) m bottomAt (c.read y ⟨i,hi⟩) := by
  have hr : Term B (data c y) m factor (divisor D) :=
    (degrees_term.mul (register h.1)).mul (register h.2)
  have hv := ((peak_term.mul hr).mul (num_term he hi)).div (den_term he hi) (c.positive _)
  have hw := (peak_term (B := B) (c := c) (y := y) (m := m)).mul ((register h.1).add (lit 1))
  exact (hv.add (hw.mul (packed_term he hi))).div hr (divisor_pos hd)

end DSA.RAM.Peak.Restore
