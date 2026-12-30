/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMRender

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable {l : List ℕ} {a : ι} {o : Out ι}

theorem Col.low (h : Col m d l) (hi : i < 128) (x : ℕ) : Col (write m i x) d l := by
  intro j hj
  rw [write_ne (by unfold loc;omega),h _ hj]

theorem Col.other (h : Col m d l) (i x : ℕ) (hd : d < 32)
    (hk : k < 32) (he : d ≠ k) : Col (write m (loc k i) x) d l := by
  intro j hj
  rw [write_ne (by unfold loc;omega),h _ hj]

theorem Col.push (h : Col m d l) (x : ℕ) : Col (write m (loc d l.length) x) d (l++[x]) := by
  intro i hi
  by_cases hh : i < l.length
  · rw [write_ne (by unfold loc;omega),List.getElem_append_left hh,h i hh]
  · have he : i = l.length := by simp at hi; omega
    subst i
    rw [write_eq,List.getElem_append_right le_rfl]
    simp

theorem Col.pushTag (h : Col m d (ys.map D.tag)) (a : ι) :
    Col (write m (loc d ys.length) (D.tag a)) d ((ys++[a]).map D.tag) := by
  simpa using h.push (D.tag a)

def results (d : ℕ) := d = 5 ∨ d = 7 ∨ d = 8

structure Recorded (D : Data ι B) (o : Out ι) (t : Mem) : Prop where
  length : t 5 = o.rs.length
  count : t 14 = o.count
  total : t 15 = o.names.length
  prev : t 20 = o.prev
  rr : Col t 5 (o.rs.map D.tag)
  names : Col t 7 (o.names.map D.tag)
  ids : Col t 8 o.ids

theorem Recorded.tick (h : Recorded D o m) (x : ℕ) : Recorded D o (write m 16 x) :=
  ⟨(write_ne (by decide) _ _).trans h.length,(write_ne (by decide) _ _).trans h.count,
    (write_ne (by decide) _ _).trans h.total,(write_ne (by decide) _ _).trans h.prev,
    h.rr.low (by decide) _,h.names.low (by decide) _,h.ids.low (by decide) _⟩

variable [DecidableEq ι]

structure Log (D : Data ι B) (m : Mem) (ys : List ι) (o : Out ι) (t : Mem) : Prop where
  frame : Frame D results m t
  order : InOrder D t ys
  keys : Stored D (finalKey D) t
  report : Recorded D o t

theorem Log.tick (h : Log D m ys o t) (x : ℕ) : Log D m ys o (write t 16 x) := by
  have := D.space
  exact ⟨h.frame.low _ (by decide),h.order.write (by omega) _,h.keys.write (by omega) _,
    h.report.tick x⟩

theorem Log.input (h : Log D m ys o t) (g : Input D m) : Input D t :=
  g.preserve h.frame (by unfold results;decide)

def keyAt := E.get (reg 96 + atSlot (reg 16))

structure Heads (D : Data ι B) (ys : List ι) (t : Mem) (j : ℕ) (i : ι) : Prop where
  input : Input D t
  order : InOrder D t ys
  keys : Stored D (finalKey D) t
  cursor : t 16 = j
  perm : ys.Perm D.xs
  active : ∃ hj : j < ys.length, ys[j] = i

theorem Heads.read (h : Heads D ys t j a) (I : Words) :
    Term B I t keyAt (finalKey D a) ∧ Term B I t (sorted (reg 16)) (D.tag a) := by
  obtain ⟨hj,he⟩ := h.active
  have hi := h.perm.mem_iff.mp (List.mem_of_getElem he)
  have hc : Term B I t (reg 16) j := register h.cursor
  have he' := (h.order.atSlot h.input hc hj).eq (congrArg D.pos he)
  exact ⟨((register h.input.base).add he').get (h.keys _ hi),
    (h.order.select h.input h.perm hc hj).eq (congrArg D.tag he)⟩

theorem Heads.write (h : Heads D ys t j a) (hi : i ≠ 16) (ho : i < D.a)
    (hp : Scratch D.n D.a results i) (x : ℕ) :
    Heads D ys (Exact.write t i x) j a :=
  ⟨h.input.preserve ((Frame.refl D results t).write _ hp) (by unfold results;decide),
    h.order.write ho _,h.keys.write ho _,(write_ne hi.symm _ _).trans h.cursor,h.perm,h.active⟩

theorem Heads.low (h : Heads D ys t j a) (i : ℕ) (hi : 14 ≤ i ∧ i < 30) (ho : i ≠ 16)
    (x : ℕ) : Heads D ys (Exact.write t i x) j a :=
  h.write ho (by have := D.space;omega) (.inr (.inl hi)) x

theorem Heads.table (h : Heads D ys t j a) (d : ℕ) (hd : results d) (hi : i < D.n)
    (x : ℕ) : Heads D ys (Exact.write t (loc d i) x) j a := by
  have h₁ : d < 32 := by unfold results at hd;omega
  exact h.write (by unfold loc;omega) (D.loc_lt h₁ hi)
    (.inr (.inr (.inr (.inr ⟨_,_,h₁,hd,hi,rfl⟩)))) x

def putResidual := set (addr 5 (reg 5)) (sorted (reg 16)) ▷ inc 5
def change := branch .equal (reg 20) keyAt (set (.lit 14) (reg 14)) (inc 14)
def putGroup := change ▷ set (addr 7 (reg 15)) (sorted (reg 16)) ▷
  set (addr 8 (reg 15)) (reg 14 - E.lit 1) ▷ set (.lit 20) keyAt ▷ inc 15
def emit := branch .equal keyAt (.lit 0) putResidual putGroup

theorem Log.putResidual (h : Log D m ys o t) (I : Words) (hc : Heads D ys t j a)
    (hs : Sound o j) (hx : finalKey D a = 0) :
    ∃ v, Runs B I emit t v 7 ∧ v 16 = j ∧ Log D m ys (addOne o a (finalKey D a)) v := by
  obtain ⟨hj,he⟩ := hc.active
  have hi := hc.perm.mem_iff.mp (List.mem_of_getElem he)
  have hn := (hj.trans_eq hc.perm.length_eq).trans_le D.limit
  have := hs.size
  have hl : o.rs.length < D.n := by omega
  have ha := D.loc_lt (by decide : 5 < 32) hl
  have hb := D.small.trans D.bound
  have h₁ := (at_loc (register h.report.length) 5).save (hc.read I).2
    ((D.tag_lt a hi).le.trans hb)
  have h₂ := bump ((write_ne (by unfold loc;omega) _ _).trans h.report.length)
    (hl.trans_le hb) (m := write t (loc 5 o.rs.length) (D.tag a)) (I := I)
  have hr := ((hc.read I).1.equal (lit 0)).use (d := putGroup) hx
    ((h₁.seq h₂).weaken (by decide : 1+1 ≤ 6))
  unfold addOne
  rw [ite_eq_left hx]
  have h' := D.space
  refine ⟨_,hr,(write_ne (by decide) _ _).trans
    ((write_ne (by unfold loc;omega) _ _).trans hc.cursor),
    (h.frame.table _ (by decide) (by unfold results;decide) hl).write _ (.inl rfl),
    (h.order.write ha _).write (by omega) _,(h.keys.write ha _).write (by omega) _,?_⟩
  have ho := h.report
  constructor
  · rw [write_eq];simp
  · rw [write_ne (by decide),write_ne (by unfold loc;omega)]; exact ho.count
  · rw [write_ne (by decide),write_ne (by unfold loc;omega)]; exact ho.total
  · rw [write_ne (by decide),write_ne (by unfold loc;omega)]; exact ho.prev
  · exact (ho.rr.pushTag a).low (by decide) _
  · exact (ho.names.other _ _ (by decide) (by decide) (by decide)).low (by decide) _
  · exact (ho.ids.other _ _ (by decide) (by decide) (by decide)).low (by decide) _

end DSA.RAM.Grouping.Cohort
