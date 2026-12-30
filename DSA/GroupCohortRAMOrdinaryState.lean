/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinarySums

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


def work (n j : ℕ) :=
  j = 5 ∨ (11 ≤ j ∧ j ≤ 16) ∨ ∃ d i, 5 ≤ d ∧ d ≤ 14 ∧ i < n ∧ j = loc d i

theorem work.reg (n : ℕ) (hj : j < 128) (h₁ : j ≠ 5) (h₂ : j < 11 ∨ 16 < j) : ¬work n j := by
  rintro (e|e|⟨d,i,_,_,_,rfl⟩) <;> (try unfold loc at *) <;> omega

theorem work.col (n : ℕ) (hd : d < 32) (he : d < 5 ∨ 14 < d) (i : ℕ) : ¬work n (loc d i) := by
  rintro (e|e|⟨d',j,hd',he',_,h⟩) <;> unfold loc at * <;> omega

theorem work.after {n : ℕ} (hj : loc 0 n ≤ j) : ¬work n j := by
  rintro (e|e|⟨d,i,_,_,_,rfl⟩) <;> unfold loc at * <;> omega

structure Input (D : Data ι B) (m : Mem) : Prop where
  cap : Code D.s D.H (m 0)
  horizon : m 9 = D.h
  count : m 55 = D.k
  length : m 56 = D.xs.length
  labels : ArrayOf m 29 D.tag D.xs
  groups : ∀ i (hi : i < D.xs.length), m (loc 30 i) = D.group D.xs[i]
  weight : ∀ i, Code D.s (D.X.height i) (m (loc 2 (D.tag i)))
  start : ∀ i, Code D.w (D.X.start i) (m (loc 3 (D.tag i)))
  stop : ∀ i, Code D.w (D.X.stop i) (m (loc 4 (D.tag i)))
  starts : ∀ i, m (loc 3 (D.tag i)) ≤ D.h
  stops : ∀ i, m (loc 4 (D.tag i)) ≤ D.h

abbrev Frame (D : Data ι B) := Area (work D.n)

theorem Input.preserve (h : Input D m) (g : Frame D m t) : Input D t := by
  have hc {d : ℕ} := work.col (d := d) D.n
  have hr {j : ℕ} := work.reg (j := j) D.n
  constructor
  · rw [g _ (hr (by decide) (by decide) (by decide))]; exact h.cap
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.horizon
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.count
  · exact (g _ (hr (by decide) (by decide) (by decide))).trans h.length
  · exact h.labels.keep g (fun _ _ => hc (by decide) (by decide) _)
  · intro j hj; rw [g _ (hc (by decide) (by decide) _),h.groups _ hj]
  · intro i; rw [g _ (hc (by decide) (by decide) _)]; exact h.weight i
  · intro i; rw [g _ (hc (by decide) (by decide) _)]; exact h.start i
  · intro i; rw [g _ (hc (by decide) (by decide) _)]; exact h.stop i
  · intro i; rw [g _ (hc (by decide) (by decide) _)]; exact h.starts i
  · intro i; rw [g _ (hc (by decide) (by decide) _)]; exact h.stops i

theorem Input.cap_pos (h : Input D m) : 0 < m 0 :=
  ((Code.zero D.s).lt h.cap D.scale).mpr D.cap

theorem scaled {s : ℕ} {u : ℚ} (hs : 0 < s) (h : Code s u i) (hu : u ≤ 1) : i ≤ s :=
  (h.le (show Code s 1 s from by simp [Code]) hs).mpr hu

theorem Input.cap_le (h : Input D m) : m 0 ≤ B := (scaled D.scale h.cap D.low).trans D.unit

theorem Frame.tick (h : Frame D m t) (v : ℕ) (hi : 11 ≤ i ∧ i ≤ 16) :
    Frame D m (write t i v) := Area.set h _ (.inr (.inl hi))

theorem Frame.store (h : Frame D m t) (v : ℕ) (hd : 5 ≤ d ∧ d ≤ 14) (hi : i < D.n) :
    Frame D m (write t (loc d i) v) := Area.set h _ (.inr (.inr ⟨_,_,hd.1,hd.2,hi,rfl⟩))

def car := Cohort.row 29 (reg 16)
def owner := Cohort.row 30 (reg 16)
def lookup (d : ℕ) := Cohort.row d owner
def attr (d : ℕ) := Cohort.row d car

structure Cursor (D : Data ι B) (m : Mem) (a : ι) : Prop where
  input : Input D m
  read : ∃ i, ∃ hi : i < D.xs.length, D.xs[i] = a ∧ m 16 = i

theorem Cursor.car (h : Cursor D m a) : Term B I m Catalogue.car (D.tag a) := by
  obtain ⟨i,hi,rfl,he⟩ := h.read
  exact (at_loc (register he) 29).get (h.input.labels i hi)

theorem Cursor.owner (h : Cursor D m a) : Term B I m Catalogue.owner (D.group a) := by
  obtain ⟨i,hi,rfl,he⟩ := h.read
  exact (at_loc (register he) 30).get (h.input.groups i hi)

theorem Cursor.tick (h : Cursor D m a) (v : ℕ) (hi : 11 ≤ i ∧ i < 16) :
    Cursor D (write m i v) a := by
  obtain ⟨j,hj,he,hc⟩ := h.read
  exact ⟨h.input.preserve ((Area.refl _ m).set _ (.inr (.inl (by omega)))),
    _,hj,he,(write_ne (by omega) _ _).trans hc⟩

theorem Cursor.store (h : Cursor D m a) (v : ℕ) (hd : 5 ≤ d ∧ d ≤ 14) (hi : i < D.n) :
    Cursor D (write m (loc d i) v) a := by
  obtain ⟨j,hj,he,hc⟩ := h.read
  exact ⟨h.input.preserve (Frame.store (D := D) (Area.refl _ m) _ hd hi),
    _,hj,he,(write_ne (by unfold loc;omega) _ _).trans hc⟩

theorem Cursor.count (h : Cursor D m a) (v : ℕ) : Cursor D (write m 5 v) a := by
  obtain ⟨j,hj,he,hc⟩ := h.read
  exact ⟨h.input.preserve ((Area.refl _ m).set _ (.inl rfl)),
    _,hj,he,(write_ne (by decide) _ _).trans hc⟩

end DSA.RAM.Grouping.Catalogue
