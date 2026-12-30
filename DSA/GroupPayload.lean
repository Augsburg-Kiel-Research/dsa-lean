/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCarryRAM

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

structure Payload (C : Config ι B) (c : Call ι) (a : ℕ) (o : Fin 3) (m : Mem) : Prop where
  lo : Code C.w c.lo (m (cell a o 0 0))
  hi : Code C.w c.hi (m (cell a o 1 0))
  count : m (cell a o 2 0) = c.count
  todo : m (cell a o 3 0) = c.todo.length
  moving : m (cell a o 4 0) = c.past.moving.length
  jobs : ∀ i (hi : i < c.todo.length), m (cell a o 5 i) = C.tag c.todo[i]
  old : ∀ i (hi : i < c.past.moving.length), m (cell a o 6 i) = C.tag c.past.moving[i]
  mass : ∀ i < C.R+1, Code C.s (c.past.mass i) (m (cell a o 7 i))

def RowsAt (C : Config ι B) (c : Call ι) (m : Mem) :=
  ∀ i ∈ c.past.moving, m (loc 1 (C.tag i)) = c.row i

variable {o' : Fin 3}
omit [DecidableEq ι] in
theorem Payload.copy (p : Payload C c a o m)
    (e : ∀ t i, i < width c.todo.length c.past.moving.length C.R t →
       n (cell d o' t i) = m (cell a o t i)) : Payload C c d o' n := by
  constructor
  · rw [e 0 0 (by change 0 < 1; decide)];exact p.lo
  · rw [e 1 0 (by change 0 < 1; decide)];exact p.hi
  · exact (e 2 _ (by change 0 < 1; decide)).trans p.count
  · exact (e 3 _ (by change 0 < 1; decide)).trans p.todo
  · exact (e 4 _ (by change 0 < 1; decide)).trans p.moving
  · exact fun i hi => (e 5 i hi).trans (p.jobs i hi)
  · exact fun i hi => (e 6 i hi).trans (p.old i hi)
  · intro i hi
    rw [e 7 i hi];exact p.mass i hi

theorem Payload.between (p : Payload C c a o m) (hg : Legal C r A c)
    (e : ∀ j, a ≤ j → j < a + basePtr C.N C.R → n j = m j) : Payload C c a o n := by
  apply p.copy
  intro t i hi
  exact e _ (by unfold cell;omega)
    (below (C.length hg.ready.records) (C.length hg.ready.tracks.nodup) hi)

theorem Payload.move (p : Payload C c (side (!b) x) o m) (hg : Legal C r A c)
    (hm : Small B m) (hv : Exact.Valid B I) (hx : afterTmp C.N C.R ≤ x)
    (hp : m 57 = x) (hr : m 52 = C.R+1) :
    ∃ n, Runs B I (carry b o) m n (charge c.todo.length c.past.moving.length C.R) ∧
      Area (target (side b x) c.todo.length c.past.moving.length C.R) m n ∧
      Payload C c (side b x) 0 n := by
  have hh : Plan C.N C.R c.todo.length c.past.moving.length x b o m :=
    ⟨hx,C.length hg.ready.records,C.length hg.ready.tracks.nodup,hp,hr,p.todo,p.moving⟩
  obtain ⟨n,hn,ha,he⟩ := carry_spec hh hm hv
  exact ⟨n,hn,ha,p.copy he⟩

omit [Fintype ι] [DecidableEq ι] in
theorem origin (o : Fin 3) (t : Fin 8) (d i : ℕ) (he : start o t = 128+d := by decide) :
    cell 0 o t i = loc d i := by
  unfold cell loc
  omega

omit [DecidableEq ι] in
theorem of_loaded (h : Loaded C c m) : Payload C c 0 0 m := by
  refine ⟨h.low,h.high,h.count,h.todo.len,h.moving.len,?_,?_,?_⟩
  · intro i hi
    rw [origin 0 5 16];exact h.todo.arr i hi
  · intro i hi
    rw [origin 0 6 15];exact h.moving.arr i hi
  · intro i hi
    rw [origin 0 7 24];exact h.mass i hi

omit [DecidableEq ι] in
theorem Payload.loaded (p : Payload C c 0 0 m) (hr : RowsAt C c m) : Loaded C c m := by
  refine ⟨p.lo,p.hi,p.count,⟨p.todo,?_⟩,⟨p.moving,?_⟩,?_,hr⟩
  · intro i hi
    rw [← origin 0 5 16];exact p.jobs i hi
  · intro i hi
    rw [← origin 0 6 15];exact p.old i hi
  · intro i hi
    rw [← origin 0 7 24];exact p.mass i hi

theorem left (h : Finished C c m) :
    Payload C (C.children c).left 0 1 m ∧ RowsAt C (C.children c).left m := by
  refine ⟨⟨h.lo,h.jobs.cut,h.count,h.jobs.left.len,h.left.len,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [origin 1 5 17];exact h.jobs.left.arr i hi
  · intro i hi
    rw [origin 1 6 20];exact h.left.arr i hi
  · intro i hi
    rw [origin 1 7 25];exact h.leftData i hi
  · intro i hi
    exact h.rows i (List.mem_filter.mp hi).1

theorem right (h : Finished C c m) :
    Payload C (C.children c).right 0 2 m ∧ RowsAt C (C.children c).right m := by
  refine ⟨⟨h.jobs.cut,h.hi,h.count,h.jobs.right.len,h.right.len,?_,?_,?_⟩,?_⟩
  · intro i hi
    rw [origin 2 5 18];exact h.jobs.right.arr i hi
  · intro i hi
    rw [origin 2 6 22];exact h.right.arr i hi
  · intro i hi
    rw [origin 2 7 26];exact h.rightData i hi
  · intro i hi
    exact h.rows i (List.mem_filter.mp hi).1

end Frames
end DSA.RAM.Grouping
