/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupLoaded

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

omit [Fintype ι] [DecidableEq ι] in
theorem Column.stable (h : Column m d r tag xs) (ha : Preserves N R P Q m n)
    (hd : d < 32) (hr : r < 128) (hp : ¬P r) (hq : ¬Q d) (hl : xs.length ≤ N) :
    Column n d r tag xs :=
  ⟨(ha.reg r hr hp).trans h.len,
    fun i hi => (ha.col d hd hq (small_slot (hi.trans_le hl) _)).trans (h.arr i hi)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Preserves.code (h : Preserves N R P Q m n) (hc : Code w z (m i))
    (hi : i < 128) (hp : ¬P i) : Code w z (n i) := by
  rw [h.reg i hi hp]
  exact hc

def entryRegs (j : ℕ) := j = 30 ∨ j = 31 ∨ j = 1 ∨ j = 43 ∨ j = 34
def entryCols (j : ℕ) := j = 16 ∨ j = 15 ∨ j = 24 ∨ j = 1

theorem Loaded.keep (h : Loaded C c m) (hg : Legal C r A c)
    (hr : Preserves C.N C.R P Q m n)
    (hp : ∀ i, entryRegs i → ¬P i) (hq : ∀ j, entryCols j → ¬Q j) :
    Loaded C c n := by
  refine ⟨hr.code h.low (by decide) (hp _ (by unfold entryRegs;decide)),
    hr.code h.high (by decide) (hp _ (by unfold entryRegs;decide)),
    (hr.reg 1 (by decide) (hp _ (by unfold entryRegs;decide))).trans h.count,
    h.todo.stable hr (by decide) (by decide) (hp _ (by unfold entryRegs;decide))
      (hq _ (by unfold entryCols;decide)) (C.length hg.ready.records),
    h.moving.stable hr (by decide) (by decide) (hp _ (by unfold entryRegs;decide))
      (hq _ (by unfold entryCols;decide)) (C.length hg.ready.tracks.nodup),?_,?_⟩
  · intro j hj
    rw [hr.col 24 (by decide) (hq _ (by unfold entryCols;decide)) (row_slot hj.le _)]
    exact h.mass j hj
  · intro i hi
    rw [hr.col 1 (by decide) (hq _ (by unfold entryCols;decide)) (small_slot (C.tags i) _)]
    exact h.rows i hi

def Config.cut (C : Config ι B) (c : Call ι) := pivot C.X c.lo c.hi C.τ c.past
def Config.batch (C : Config ι B) (c : Call ι) := c.todo.filter (active C.X (C.cut c))
def Config.rest (C : Config ι B) (c : Call ι) :=
  c.todo.filter (fun i => !(active C.X (C.cut c) i))
def Config.residual (C : Config ι B) (c : Call ι) := (splitCohort C.X C.tag C.τ (C.batch c)).1
def Config.groups (C : Config ι B) (c : Call ι) := (splitCohort C.X C.tag C.τ (C.batch c)).2
def Config.table (C : Config ι B) (c : Call ι) :=
  stack C.X C.τ c.count c.row c.past (C.residual c)
def Config.children (C : Config ι B) (c : Call ι) := split C.X C.tag C.τ c

theorem Legal.batch (h : Legal C r A c) : (C.batch c).Nodup := h.ready.records.filter _

omit [DecidableEq ι] in
theorem Config.active_batch (C : Config ι B) (c : Call ι) :
    ∀ i ∈ C.batch c, C.X.Active i (C.cut c) :=
  fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2

theorem Legal.active_len (h : Legal C r A c) : (C.batch c).length ≤ C.N :=
  C.length h.batch

end DSA.RAM.Grouping
