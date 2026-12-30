/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupConfig

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
variable [Fintype ι] [DecidableEq ι]
variable {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Box (active mem_touching mem_changing)
open DSA.Box.Auxiliary (mem_persistent persist_le)
open Finset

/-- The request table need only store the current row on the
changing old requests. Full-range labels are included in mass. -/
structure Loaded (C : Config ι B) (c : Call ι) (m : Mem) : Prop where
  low : Code C.w c.lo (m 30)
  high : Code C.w c.hi (m 31)
  count : m 1 = c.count
  todo : Column m 16 43 C.tag c.todo
  moving : Column m 15 34 C.tag c.past.moving
  mass : Vector m 24 (C.R+1) C.s c.past.mass
  rows : ∀ i ∈ c.past.moving, m (loc 1 (C.tag i)) = c.row i

structure Legal (C : Config ι B) (r : ℕ) (A : Finset ι) (c : Call ι) : Prop where
  ready : Ready C.X C.τ r A c
  depth : r ≤ C.maxDepth
  low : Grid C.w r c.lo
  high : Grid C.w r c.hi

theorem Legal.moving (h : Legal C r A c) {i : ι} (hi : i ∈ c.past.moving) : i ∈ A := by
  have he := List.mem_toFinset.mpr hi
  rw [h.ready.tracks.exact_set] at he
  exact (mem_touching.mp (mem_changing.mp he).1).1

theorem Legal.mass (h : Legal C r A c) (j : ℕ) : c.past.mass j ≤ 1 := by
  rw [h.ready.tracks.exact_mass]
  refine le_trans ?_ (persist_le (D := c.domain) C.small.peak A
    (t := c.lo) ⟨le_rfl,h.ready.proper⟩)
  unfold DSA.Box.Auxiliary.added
  apply sum_le_sum
  intro i hi
  split
  · exact le_rfl
  · exact (C.X.pos _).le

theorem Legal.count (h : Legal C r A c) : c.count ≤ C.R := C.rows _ h.ready.limit

theorem Legal.time (_h : Legal C r A c) (hf : InputFields C m) :
    ∀ i ∈ c.past.moving, event C.X c.lo i ≤ decode C.w (m 9) := by
  intro i _
  have hx := (hf.stop i).le (decode_code C.unit (m 9)) C.unit
  have ht := hx.mp (by rw [hf.horizon];exact hf.limit i)
  unfold event
  split
  · exact ht
  · exact (C.X.valid i).le.trans ht

theorem Loaded.inputs (h : Loaded C c m) (hg : Legal C r A c) (hf : InputFields C m) :
    Source C.X C.tag c.todo C.w B 16 43 m :=
  ⟨hf.ends _,h.todo.len,h.todo.arr,fun i _ => (C.tags i).le.trans C.count,
    (C.length hg.ready.records).trans C.count⟩

theorem Loaded.changes (h : Loaded C c m) (hg : Legal C r A c) (hf : InputFields C m) :
    Changes C.X C.tag c.lo c.past.moving C.s C.w B m := by
  have hn := hg.ready.tracks.nodup
  refine ⟨C.scale,C.unit,h.low,h.moving.len,(C.length hn).trans C.count,
    h.moving.arr,fun i _ => hf.start i,fun i _ => hf.stop i,fun i _ => hf.height i,?_⟩
  simpa only [zero_add] using C.room hn (show (0:ℚ) ≤ 1 by decide)

theorem Loaded.stock (h : Loaded C c m) (hg : Legal C r A c) (hf : InputFields C m) :
    Stock C.X C.tag c.past.moving c.row c.past.mass C.s (C.R+1) B m :=
  ⟨hf.rows,h.mass,h.rows,fun i hi =>
    (hg.ready.valid.bound i (hg.moving hi)).trans_le (Nat.le_succ_of_le hg.count),
    fun i _ => hf.height i,(C.length hg.ready.tracks.nodup).trans C.count,
    fun j _ => C.room hg.ready.tracks.nodup (hg.mass j)⟩

end DSA.RAM.Grouping
