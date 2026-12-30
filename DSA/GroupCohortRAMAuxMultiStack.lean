/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiEvents
public import DSA.BoxRAMColumns

@[expose] public section

/-!
# Stack implementation of the sweep

The row column occupies a draft vector. A stack immediately beyond
it stores the free colors, with its top at the highest used address.
The scratch stack is discarded when the row column is sealed.
-/
namespace DSA.RAM.UnitHeap.Multi.Events
open Exact Exact.Term
open Exact.VectorSort (Arr)
open scoped DSA.RAM.Block
variable {X : Instance ℕ} {l r row : ℕ → ℕ} {n i j e k x y B w : ℕ}
    {done : ℕ → Prop} {live : Finset ℕ} {free : List ℕ}
    {m t u : Mem} {I : Words} {c : Cmd}

def headEvent := entry 132 (reg 1)
def address := reg 0 + E.lit 1 + headEvent / E.lit 2
def base := reg 0 + E.lit 1 + reg 130
def openNew := set address (reg 3) ▷ inc 3
def reuse := set address (.get (base + (reg 4 - E.lit 1))) ▷ set (.lit 4) (reg 4 - E.lit 1)
def closeOld := set (base + reg 4) (.get address) ▷ inc 4
def process := branch .less (headEvent % E.lit 2) (.lit 1)
  (branch .equal (reg 4) (.lit 0) openNew reuse) closeOld

structure Table (m : Mem) (n : ℕ) (done : ℕ → Prop) (row : ℕ → ℕ)
    (free : List ℕ) (k : ℕ) (t : Mem) : Prop where
  draft : Draft m t
  used : t 3 = k
  count : t 4 = free.length
  data : ∀ i, done (2*i) → t (m 0+1+i) = row i
  stack : Arr t (m 0+1+n) free.reverse

def State (m : Mem) (X : Instance ℕ) (n : ℕ) (done : ℕ → Prop) (t : Mem) :=
  ∃ row live free k, Record X n done row live free k ∧ Table m n done row free k t

theorem State.tick (h : State m X n done t) (hs : Space B m w) (j : ℕ) :
    State m X n done (write t 1 j) := by
  obtain ⟨row,live,free,k,hr,ht⟩ := h
  have := hs.start
  exact ⟨_,_,_,_,hr,ht.draft.temp hs _ (by decide),
    (write_ne (by decide) _ _).trans ht.used,(write_ne (by decide) _ _).trans ht.count,
    fun _ hi => (write_ne (by omega) _ _).trans (ht.data _ hi),ht.stack.write _ _ (by omega)⟩

theorem Table.start (h : Table m n done row free k t) (hf : ¬ done (2*i))
    (hs : Space B m w) (hw : 2*n+1 ≤ w) (hi : i < n) (x : ℕ) :
    Table m n (mark done (2*i)) (Function.update row i x) free k (write t (m 0+1+i) x) := by
  have := hs.start
  have := hs.room
  refine ⟨h.draft.write _ (by rw [hs.boundary];omega) (.inr (by omega)),
    (write_ne (by omega) _ _).trans h.used,(write_ne (by omega) _ _).trans h.count,?_,
    h.stack.write _ _ (by omega)⟩
  intro j hj
  rcases hj with hj|hj
  · have hne : j ≠ i := fun e => hf (e ▸ hj)
    rw [write_ne (by omega),h.data _ hj,Function.update_of_ne hne]
  · have : j = i := by omega
    subst j
    rw [write_eq,Function.update_self]

theorem Table.fresh (h : Table m n done row free k t) (hs : Space B m w) :
    Table m n done row free (k+1) (write t 3 (k+1)) := by
  have := hs.start
  exact ⟨h.draft.temp hs _ (by decide),write_eq ..,(write_ne (by decide) _ _).trans h.count,
    fun _ hi => (write_ne (by omega) _ _).trans (h.data _ hi),h.stack.write _ _ (by omega)⟩

theorem Table.last (h : Table m n done row (x::free) k t) :
    t (m 0+1+n+free.length) = x := by
  have hh := h.stack
  rw [List.reverse_cons] at hh
  rw [hh _ (by simp),List.getElem_append_right (by simp)]
  simp

theorem Table.pop (h : Table m n done row (x::free) k t) (hs : Space B m w) :
    Table m n done row free k (write t 4 free.length) := by
  have := hs.start
  refine ⟨h.draft.temp hs _ (by decide),(write_ne (by decide) _ _).trans h.used,write_eq ..,
    fun _ hi => (write_ne (by omega) _ _).trans (h.data _ hi),?_⟩
  have hh := h.stack.write 4 free.length (by omega)
  rw [List.reverse_cons] at hh
  intro i hi
  rw [hh _ (by simp only [List.length_append];omega),List.getElem_append_left hi]

theorem Table.push (h : Table m n done row free k t) (hs : Space B m w)
    (hw : 2*n+1 ≤ w) (hn : free.length < n) (hb : ∀ i, done (2*i) → i < n) (i : ℕ) :
    Table m n (mark done (2*i+1)) row (row i::free) k
      (write (write t (m 0+1+n+free.length) (row i)) 4 (free.length+1)) := by
  have := hs.start
  have := hs.room
  have hh := h.stack.push (row i)
  rw [List.length_reverse] at hh
  refine ⟨(h.draft.write _ (by rw [hs.boundary];omega) (.inr (by omega))).temp hs _ (by decide),
    (write_ne (by decide) _ _).trans ((write_ne (by omega) _ _).trans h.used),write_eq ..,?_,?_⟩
  · intro j hj
    have hu := Or.resolve_right hj (by omega)
    have := hb _ hu
    rw [write_ne (by omega),write_ne (by omega),h.data _ hu]
  · rw [List.reverse_cons]
    exact hh.write _ _ (by omega)

theorem process_start (hs : Space B m w) (hw : 2*n+1 ≤ w) (hn : m 130 = n)
    (h : State m X n done t) (ht : Turn l r n done (2*i)) (hr : Recover.Ranked X l r)
    (he : Term B I t headEvent (2*i)) :
    ∃ u, Runs B I process t u 4 ∧ u 1 = t 1 ∧ State m X n (mark done (2*i)) u := by
  obtain ⟨row,live,free,k,hg,h⟩ := h
  have := hs.start
  have := hs.room
  have := hg.bound
  have hi : i < n := by have := ht.bound;omega
  have ha := (he.mod (lit 2) (by decide)).lt (lit 1)
  have he' := ((he.div (lit 2) (by decide)).eq (show 2*i/2 = i by omega))
  have hd : Term B I t address (m 0+1+i) := ((register h.draft.pos).add (lit 1)).add he'
  cases free with
  | nil =>
    have hnew := hg.create ht hr
    have := hnew.bound
    have hb := (register (B:=B) (I:=I) h.count).equal (lit 0)
    have hx := hd.save (register h.used) (by omega)
    have hu := h.start ht.fresh hs hw hi k
    have hz := bump (I:=I) hu.used (by omega : k < B)
    have run := ha.use (c:=branch .equal (reg 4) (.lit 0) openNew reuse) (d:=closeOld) (by omega) (hb.use (c:=openNew) (d:=reuse) rfl (hx.seq hz))
    refine ⟨_,run,?_,_,_,_,_,hnew,hu.fresh hs⟩
    exact (write_ne (by decide) _ _).trans (write_ne (by omega) _ _)
  | cons x free =>
    have hpop := hg.pop ht hr
    have := (hg.unused x (by simp)).1
    have hb := (register (B:=B) (I:=I) h.count).equal (lit 0)
    have hc := (register (B:=B) (I:=I) h.count).sub (lit 1) (by simp)
    have hn : t 130 = n := (h.draft.vars 130 (by decide)).trans hn
    have hf : Term B I t base (m 0+1+n) := ((register h.draft.pos).add (lit 1)).add (register hn)
    have hx := hd.save ((hf.add hc).get h.last) (by omega)
    have hu := h.start ht.fresh hs hw hi x
    have hy := (register (B:=B) (I:=I) hu.count).sub (lit 1) (by simp)
    have := hg.total
    rw [List.length_cons] at this
    have hz := hy.assign 4 (by simp only [List.length_cons];omega)
    have run := ha.use (c:=branch .equal (reg 4) (.lit 0) openNew reuse) (d:=closeOld) (by omega) (hb.miss (c:=openNew) (d:=reuse) (by simp) (hx.seq hz))
    refine ⟨_,run,?_,_,_,_,_,hpop,hu.pop hs⟩
    exact (write_ne (by decide) _ _).trans (write_ne (by omega) _ _)

theorem process_stop (hs : Space B m w) (hw : 2*n+1 ≤ w) (hn : m 130 = n)
    (h : State m X n done t) (ht : Turn l r n done (2*i+1)) (hr : Recover.Ranked X l r)
    (he : Term B I t headEvent (2*i+1)) :
    ∃ u, Runs B I process t u 4 ∧ u 1 = t 1 ∧ State m X n (mark done (2*i+1)) u := by
  obtain ⟨row,live,free,k,hg,h⟩ := h
  have := hs.start
  have := hs.room
  have hp := hg.push ht hr
  have hh : free.length < n := by
    have hu := hp.total
    rw [List.length_cons] at hu
    have := hg.bound
    omega
  have ha := (he.mod (lit 2) (by decide)).lt (lit 1)
  have he' := ((he.div (lit 2) (by decide)).eq (show (2*i+1)/2 = i by omega))
  have hd : Term B I t address (m 0+1+i) := ((register h.draft.pos).add (lit 1)).add he'
  have hn' := (h.draft.vars 130 (by decide)).trans hn
  have hf : Term B I t base (m 0+1+n) := ((register h.draft.pos).add (lit 1)).add (register hn')
  have hi := ht.started hr
  have hx := (hf.add (register h.count)).save (hd.get (h.data _ hi))
    (((hg.jobs _ hi).2.le.trans hg.bound).trans (by omega))
  have hc : write t (m 0+1+n+free.length) (row i) 4 = free.length :=
    (write_ne (by omega) _ _).trans h.count
  have hz := bump (I:=I) hc (by omega : free.length < B)
  have run := ha.miss (c:=branch .equal (reg 4) (.lit 0) openNew reuse) (d:=closeOld) (by omega) ((hx.seq hz).weaken (by decide : 1+1 ≤ 3))
  refine ⟨_,run,?_,_,_,_,_,hp,
    h.push hs hw hh (fun _ hj => (hg.jobs _ hj).1) i⟩
  exact (write_ne (by decide) _ _).trans (write_ne (by omega) _ _)

end DSA.RAM.UnitHeap.Multi.Events
