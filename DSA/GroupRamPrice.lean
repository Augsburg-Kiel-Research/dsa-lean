/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRamNode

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

/-- Cost per processed record, before multiplying by the price
of a RAM tick and the fixed program counter overhead. -/
def Config.rate (C : Config ι B) :=
  16*(C.H.size+1) + 19 + 160*((Cohort.U C.N C.s C.H).size+1) + 20*(C.R+1) + 64*(C.R+1)

theorem Legal.price (h : Legal C (r+1) A c) :
    C.nodeCost c ≤ C.rate*(c.size+1) := by
  let L := c.size+1
  have he := h.volume
  have hl : (C.batch c).length ≤ c.todo.length := List.length_filter_le _ _
  have hx : c.past.moving.length+(C.residual c).length+1 ≤ L := by
    unfold L Call.size; omega
  have hp : cutCost C.H c.past.moving.length ≤ 16*(C.H.size+1)*L := by
    apply (cutCost_bound ..).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : Cohort.cost C.N C.s C.H (C.batch c).length ≤
      160*((Cohort.U C.N C.s C.H).size+1)*L := by
    apply (Cohort.cost_bound ..).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_left _ (by unfold L Call.size;omega)
  have hs : stackCost C.R c.past.moving.length (C.residual c).length ≤ 20*(C.R+1)*L :=
    (stackCost_le ..).trans (Nat.mul_le_mul_left _ hx)
  have ht : sendCost (C.R+1) (c.past.moving++C.residual c).length ≤ 64*(C.R+1)*L := by
    rw [List.length_append]
    apply le_trans _ (Nat.mul_le_mul_left _ hx)
    unfold sendCost totalsCost
    nlinarith [Nat.zero_le (C.R*(c.past.moving.length+(C.residual c).length))]
  have hh : 19*c.todo.length+9 ≤ 19*L := by unfold L Call.size;omega
  change _ ≤ C.rate*L
  unfold Config.nodeCost Config.classCost Config.rate
  rw [add_mul,add_mul,add_mul,add_mul]
  omega

end DSA.RAM.Grouping
