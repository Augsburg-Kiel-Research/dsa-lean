/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxCopy
public import DSA.GroupCohortRAMAuxRegion
public import DSA.GroupCohortRAMAuxSweep

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v d x y l : ℕ} {xs ys zs : List ι} {b c : ι} {P Q : ℕ → Prop}

variable {p : D.Group} {ps : List D.Group} {a : ι} {z : ℚ} {q rate : ℕ} {cmd : Cmd}


theorem in_S (p : D.Group) (hb : b ∈ p.members) : b ∈ D.S :=
  (component_of p.label.property (p.mem.mp hb)).1

theorem flat_S (ps : List D.Group) (hb : b ∈ ps.flatMap Packet.members) : b ∈ D.S := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hb
  exact in_S p hp

structure Tape (D : Data ι B) (m : Mem) (i : ℕ) (ys : List ι) : Prop where
  data : Fields D m
  len : m 19 = D.xs.length
  rest : i + ys.length = D.xs.length
  labels : Slice D m i ys
  rows : Rows D m i ys

theorem Tape.keep (h : Tape D m i ys) (g : Patch D xs x m t) (hx : D.off ≤ x)
    (gs : ∀ i ∈ xs, i ∈ D.S) : Tape D t i ys := by
  refine ⟨h.data.keep (g.main hx gs),g.too.trans h.len,h.rest,?_,?_⟩
  · intro j hj
    rw [g.slice (.inl rfl) (by have := h.rest;have := D.len;omega),h.labels j hj]
  · intro j hj
    rw [g.slice (.inr rfl) (by have := h.rest;have := D.len;omega),h.rows j hj]

theorem Tape.preserve (h : Tape D m i ys) (g : Patch D p.members x m t) (hx : D.off ≤ x) :
    Tape D t i ys := h.keep g hx (fun _ hb => in_S p hb)

theorem Tape.tick (h : Tape D m i ys) (v : ℕ) (hj : 11 ≤ j ∧ j ≤ 18) :
    Tape D (write m j v) i ys :=
  h.keep (Patch.scratch (D:=D) (x:=D.off) (xs:=[]) (Area.refl _ _) _ hj)
    le_rfl (by simp)

theorem Tape.tail (h : Tape D m i (b :: ys)) : Tape D m (i+1) ys := by
  refine ⟨h.data,h.len,by have := h.rest;simp at this;omega,?_,?_⟩
  · intro j hj
    have hh := h.labels (j+1) (by simpa using hj)
    rw [List.getElem_cons_succ] at hh
    rwa [show i+1+j = i+(j+1) by omega]
  · intro j hj
    have hh := h.rows (j+1) (by simpa using hj)
    rw [List.getElem_cons_succ] at hh
    rwa [show i+1+j = i+(j+1) by omega]

theorem Tape.left (h : Tape D m i (xs++ys)) : Slice D m i xs := by
  intro j hj
  have hh := h.labels j (by simp;omega)
  rwa [List.getElem_append_left hj] at hh

theorem Tape.lt (h : Tape D m i (b :: ys)) : i < D.xs.length := by
  have := h.rest
  simp at this
  omega

theorem Tape.end_index (h : Tape D m i []) : i = D.xs.length := by simpa using h.rest

def car := Cohort.row 15 (reg 11)
def line := Cohort.row 18 (reg 11)
def left := Cohort.row 3 car
def right := Cohort.row 4 car

theorem Tape.car (h : Tape D m i (b :: ys)) (hc : m 11 = i) :
    Term B I m AuxCatalogue.car (D.tag b) :=
  (at_loc (register hc) 15).get (h.labels 0 (by simp))

theorem Tape.line (h : Tape D m i (b :: ys)) (hc : m 11 = i) :
    Term B I m AuxCatalogue.line (D.r b) :=
  (at_loc (register hc) 18).get (h.rows 0 (by simp))

theorem Tape.past (h : Tape D m i (b :: ys)) (hc : m 11 = i) :
    Term B I m AuxCatalogue.left (m (loc 3 (D.tag b))) :=
  (at_loc (h.car hc) 3).get rfl

theorem Tape.future (h : Tape D m i (b :: ys)) (hc : m 11 = i) :
    Term B I m AuxCatalogue.right (m (loc 4 (D.tag b))) :=
  (at_loc (h.car hc) 4).get rfl

theorem Data.one (D : Data ι B) : 1 ≤ B := (Nat.succ_pos _).trans_le D.cap

def test := branch .less (reg 11) (reg 19)
def overlap := conjunction (branch .equal (reg 12) line) (branch .less left (reg 14))
def on := set (.lit 15) (.lit 1)
def off := zero 15
def check := test (overlap on off) off

theorem check_more (I : Words) (h : Tape D m i (b :: ys)) (hc : m 11 = i)
    (hr : m 12 = D.r a) (hv : Code D.w z (m 14)) (hn : D.r a = D.r b ∧ D.X.start b < z) :
    Runs B I check m (write m 15 1) 4 := by
  have hh := (register (B:=B) (I:=I) hc).lt (register h.len)
  have he := ((register (B:=B) (I:=I) hr).equal (h.line hc)).and
    ((h.past hc).lt (register (i:=14) rfl))
  have hs := (lit (B:=B) (I:=I) (m:=m) 1).assign 15 D.one
  have hu := he.use (d:=off) ⟨hn.1,((h.data.start b).lt hv D.unit).mpr hn.2⟩ hs
  have hq := hh.use (d:=off) h.lt hu
  exact hq

theorem check_stop (I : Words) (h : Tape D m i ys) (hc : m 11 = i)
    (hr : m 12 = D.r a) (hv : Code D.w z (m 14))
    (hn : ∀ b bs, ys = b :: bs → ¬ (D.r a = D.r b ∧ D.X.start b < z)) :
    Runs B I check m (write m 15 0) 4 := by
  have hh := (register (B:=B) (I:=I) hc).lt (register h.len)
  have hs : Runs B I off m (write m 15 0) 1 := (lit 0).assign 15 (Nat.zero_le B)
  cases ys with
  | nil =>
    have hu := hh.miss (c:=overlap on off) (by rw [h.end_index];omega) hs
    exact hu.weaken (by decide)
  | cons b ys =>
    have he := ((register (B:=B) (I:=I) hr).equal (h.line hc)).and
      ((h.past hc).lt (register (i:=14) rfl))
    have hu := he.miss (c:=on) (fun e => hn b _ rfl
      ⟨e.1,((h.data.start b).lt hv D.unit).mp e.2⟩) hs
    have hq := hh.use (d:=off) h.lt hu
    exact hq

end DSA.RAM.Grouping.AuxCatalogue
