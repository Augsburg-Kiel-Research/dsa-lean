/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitConstants
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block
set_option maxRecDepth 8192

variable {n d B j : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem}

def stampAt (e : E) := E.read (e + E.lit 2)
def first := stampAt (reg 40)
def last := stampAt (Order.jobs + reg 40)

theorem stampTerm {e : E} (u : Term B (data X d) m e j) (hj : j < 2*n) :
    Term B (data X d) m (stampAt e) ((sheet X d).stamp j) := by
  refine (u.add (lit 2)).read (by rw [length];omega) ?_
  rw [front (by omega),Order.Sheet.load_eq _ (by omega),Order.Sheet.field,ite_eq_right
    (by omega),ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel]

theorem lhsTerm (i : Fin n) (u : m 40 = i.val) :
    Term B (data X d) m first (Near.left X i) := by
  apply (stampTerm (register u) (by omega)).eq
  rw [Order.Sheet.stamp,dite_eq_left i.isLt];rfl

theorem rhsTerm (i : Fin n) (u : m 40 = i.val) :
    Term B (data X d) m last (Near.right X i) := by
  apply (stampTerm (jobs.add (register u)) (by omega)).eq
  rw [Order.Sheet.stamp,dite_eq_right (by omega),Nat.add_sub_cancel_left,dite_eq_left i.isLt];rfl

theorem sizeTerm (i : Fin n) (u : m 40 = i.val) :
    Term B (data X d) m (Order.heightAt (reg 40)) (Near.size X d i) := by
  refine ((((lit 2).mul jobs).add (lit 2)).add (register u)).read (by rw [length];omega) ?_
  rw [front (by omega),Order.Sheet.load_eq _ (by omega),Order.Sheet.field,ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,dite_eq_left i.isLt];rfl

def put (c : ℕ) (e : E) := set (addr c (reg 40)) e
def rowCode :=
  put 2 (E.lit 4 * reg 18 * Order.heightAt (reg 40)) ▷
  put 3 (reg 60 * first) ▷ put 4 (reg 60 * last) ▷
  put 31 (observedAt (reg 40)) ▷ put 0 (reg 40)
def loadRows := scan 40 Order.jobs rowCode
def loadCost (n : ℕ) := 1+(n*(5+1+1)+1)

structure Row (X : Instance (Fin n)) (d : ℕ) (i : Fin n) (m : Mem) : Prop where
  height : m (loc 2 i.val) = 4*q d^18*Near.size X d i
  start : m (loc 3 i.val) = unit n * Near.left X i
  stop : m (loc 4 i.val) = unit n * Near.right X i
  screen : m (loc 31 i.val) = Nominal.observed X d i
  tag : m (loc 0 i.val) = i.val

structure Cursor (n d j : ℕ) (m : Mem) : Prop where
  index : m 40 = j
  den : m 18 = q d ^ 18
  width : m 60 = unit n

omit [Nonempty (Fin n)] in
theorem Cursor.put (p : Cursor n d j m) (c x : ℕ) :
    Cursor n d j (write m (loc c j) x) :=
  ⟨(write_ne (by unfold loc;omega) ..).trans p.index,
    (write_ne (by unfold loc;omega) ..).trans p.den,
    (write_ne (by unfold loc;omega) ..).trans p.width⟩

omit [Nonempty (Fin n)] in
theorem Cursor.store (p : Cursor n d j m) (c : ℕ) {e : E} {x : ℕ} {I : Words}
    (a : Term B I m e x) (h : x ≤ B)
    (fa : Fit (addr c (reg 40)) := by decide) (fb : Fit e := by decide) :
    Runs B I (Init.put c e) m (write m (loc c j) x) 1 :=
  (at_loc (register p.index) c).save a h fa fb

omit [Nonempty (Fin n)] in
theorem scaled_le (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) (i : Fin n) :
    4*q d^18*Near.size X d i ≤ B := by
  apply (Nat.mul_le_mul_left _ (size_le X d i)).trans
  rw [mul_right_comm]
  exact h.factor X hd

omit [Nonempty (Fin n)] in
theorem end_le (X : Instance (Fin n)) (i : Fin n) : unit n*Near.right X i ≤ horizon n :=
  Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Near.right_lt X i).le)

omit [Nonempty (Fin n)] in
theorem start_le (X : Instance (Fin n)) (i : Fin n) : unit n*Near.left X i ≤ horizon n :=
  (Nat.mul_le_mul_left _ ((Near.left_lt_right X i i).mpr (X.valid i)).le).trans (end_le X i)

def fields (i j : ℕ) :=
  j = loc 2 i ∨ j = loc 3 i ∨ j = loc 4 i ∨ j = loc 31 i ∨ j = loc 0 i

theorem row_run (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) (i : Fin n)
    (a : Cursor n d i.val m) :
    ∃ t, Runs B (data X d) rowCode m t 5 ∧ Row X d i t ∧ Area (fields i.val) m t := by
  have b := a.put 2 (4*q d^18*Near.size X d i)
  have c := b.put 3 (unit n*Near.left X i)
  have u := c.put 4 (unit n*Near.right X i)
  have v := u.put 31 (Nominal.observed X d i)
  have hn := h.jobs
  have ha := a.store 2 (((lit 4).mul (register a.den)).mul
    (sizeTerm i a.index)) (scaled_le X hd h i)
  have hb := b.store 3 ((register b.width).mul (lhsTerm (X := X) (d := d) i b.index))
    ((start_le X i).trans h.horizon)
  have hc := c.store 4 ((register c.width).mul (rhsTerm (X := X) (d := d) i c.index))
    ((end_le X i).trans h.horizon)
  have hu := u.store 31 (observedTerm (X := X) (d := d) (register u.index) i.isLt)
    (h.observed X hd i)
  have hv := v.store 0 (register (I := data X d) v.index) (by omega : i.val ≤ B)
  have hs := ha.seq (hb.seq (hc.seq (hu.seq hv)))
  unfold rowCode
  refine ⟨_,hs,?_,?_⟩
  · constructor <;> (repeat rw [write_ne (by unfold loc;omega)]) <;> exact write_eq ..
  intro j hj
  unfold fields at hj
  repeat rw [write_ne (by omega)]

def touched (n j : ℕ) := j = 40 ∨ ∃ i < n, fields i j

omit [Nonempty (Fin n)] in
theorem unaffected (hj : j < 128) (h : j ≠ 40) : ¬ touched n j := by
  rintro (he|⟨i,_,hi⟩)
  · exact h he
  unfold fields loc at hi
  omega

theorem Row.keep {i : Fin n} (p : Row X d i m) (h : Area (fields j) m t) (hj : i.val < j) :
    Row X d i (write t 40 (j+1)) := by
  constructor <;> rw [write_ne (by unfold loc;omega),h _ (by unfold fields loc;omega)]
  · exact p.height
  · exact p.start
  · exact p.stop
  · exact p.screen
  exact p.tag

theorem load_run (hd : 0 < d) (h : Space n d B) (a : Initial X d B m) :
    ∃ t, Runs B (data X d) loadRows m t (loadCost n) ∧ Area (touched n) m t ∧
      ∀ i, Row X d i t := by
  let R (j : ℕ) (t : Mem) := t 40 = j ∧ Area (touched n) m t ∧ ∀ i : Fin n, i.val < j → Row X d i t
  have init : R 0 (write m 40 0) :=
    ⟨write_eq ..,(Area.refl _ m).set _ (.inl rfl),fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  have work (j : ℕ) (hj : j < n) (u : Mem) (hu : R j u) :
      ∃ v, Runs B (data X d) rowCode u v 5 ∧ v 40 = j ∧ R (j+1) (write v 40 (j+1)) := by
    have hc : Cursor n d j u := ⟨hu.1,
      (hu.2.1 _ (unaffected (by decide) (by decide))).trans a.header.denominator,
      (hu.2.1 _ (unaffected (by decide) (by decide))).trans a.header.width⟩
    obtain ⟨v,hv,hr,hf⟩ := row_run X hd h ⟨j,hj⟩ hc
    have ht : Area (touched n) m v := hu.2.1.trans
      (hf.mono (fun _ hh => Or.inr ⟨j,hj,hh⟩))
    refine ⟨_,hv,(hf _ (by unfold fields loc;simp;omega)).trans hu.1,write_eq ..,
      ht.set _ (.inl rfl),?_⟩
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with he|hl
    · have he' : i = ⟨j,hj⟩ := Fin.ext he
      subst i
      constructor <;> rw [write_ne (by unfold loc;omega)]
      · exact hr.height
      · exact hr.start
      · exact hr.stop
      · exact hr.screen
      exact hr.tag
    exact (hu.2.2 i hl).keep hf hl
  have := h.jobs
  obtain ⟨t,ht,_,hf,hr⟩ := scanning (b := Order.jobs) R (fun _ _ _ a => ⟨a.1,jobs⟩)
    (by omega : n ≤ B) work init
  exact ⟨_,ht,hf,fun i => hr i i.isLt⟩

end DSA.RAM.Peak.Init
