/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupClassify
public import DSA.GroupCohortRAMOrdinaryBalance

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

theorem Legal.cut (h : Legal C r A c) : Cut C.X A c.lo c.hi C.τ (C.cut c) :=
  pivot_spec h.ready.valid C.small.pos h.ready.proper h.ready.tracks

theorem Legal.cohort (h : Legal C r A c) :
    (C.residual c).Sublist (C.batch c) ∧
      ∑ i ∈ (C.residual c).toFinset, C.X.height i ≤ 7*C.τ^2 := by
  have hh := cohort_spec C.tag C.small.pos C.small.small C.small.peak C.small.tiny
    h.batch (C.active_batch c)
  exact ⟨hh.1,hh.2.2.2⟩

theorem Legal.remainder (h : Legal C r A c) :
    (C.residual c).Sublist c.todo := h.cohort.1.trans List.filter_sublist

theorem Legal.residuals (h : Legal C r A c) : (C.residual c).Nodup :=
  h.remainder.nodup h.ready.records

theorem Legal.disjoint (h : Legal C r A c) : Disjoint A (C.residual c).toFinset :=
  h.ready.fresh.mono_right fun _ hi =>
    List.mem_toFinset.mpr (h.remainder.subset (List.mem_toFinset.mp hi))

theorem Legal.merged (h : Legal C r A c) : (c.past.moving ++ C.residual c).Nodup := by
  refine List.nodup_append.mpr ⟨h.ready.tracks.nodup,h.residuals,?_⟩
  intro i hi j hj e
  subst j
  exact disjoint_left.mp h.disjoint (h.moving hi) (List.mem_toFinset.mpr hj)

theorem Legal.applied (h : Legal C r A c) :
    DSA.Machine.Tiny.Applied C.X c.domain A (C.residual c).toFinset C.τ c.count c.row
      {C.cut c} (C.table c).count (C.table c).row :=
  stack_spec h.ready.valid C.small.pos C.small.small C.small.peak C.small.tiny h.cut
    h.ready.tracks h.residuals h.disjoint h.cohort.2
    (fun i hi => C.active_batch c i (h.cohort.1.subset hi))

theorem Legal.fit (h : Legal C r A c) : (C.table c).count ≤ C.R :=
  C.rows _ (row_limit C.small.peak C.small.small ⟨c.lo,le_rfl,h.ready.proper⟩ h.ready.limit h.applied)

theorem Legal.number (h : Legal C r A c) :
    ∀ i ∈ c.past.moving ++ C.residual c, (C.table c).row i < C.R+1 := by
  intro i hi
  apply lt_of_lt_of_le _ (Nat.le_succ_of_le h.fit)
  apply h.applied.bound
  exact mem_union.mpr ((List.mem_append.mp hi).imp (fun hi => h.moving hi) List.mem_toFinset.mpr)

theorem Legal.volume (h : Legal C r A c) :
    (C.residual c).length + (C.groups c).flatten.length = (C.batch c).length :=
  Catalogue.split_length C.small h.batch C.tags (C.active_batch c)

theorem Legal.fork (h : Legal C (r+1) A c) :
    ∃ S, Legal C r S (C.children c).left ∧ Legal C r S (C.children c).right ∧
      (C.children c).left.size + (C.children c).right.size ≤ c.size := by
  obtain ⟨S,hl,hr,he,_⟩ := split_spec C.tag C.small h.ready
  have hd : r ≤ C.maxDepth := (Nat.le_succ _).trans h.depth
  have hp : Grid C.w r (C.cut c) := pivot_grid h.low h.high
    (fun j _ => ⟨(C.startGrid j).weaken hd,(C.stopGrid j).weaken hd⟩)
    h.ready.tracks.nodup C.small.pos
  exact ⟨S,⟨hl,hd,h.low.weaken (Nat.le_succ _),hp⟩,⟨hr,hd,hp,h.high.weaken (Nat.le_succ _)⟩,he⟩

end DSA.RAM.Grouping
