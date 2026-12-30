/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRecord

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
open DSA.Machine.Boxing.Outer (Answer combine)
open DSA.Machine.Tiny.Forest (answer)
variable {Y Z : Answer}

def demand (Y : Answer) := Catalogue.amount Y + Y.2.length

theorem demand_append (Y Z : Answer) : demand (combine Y Z) = demand Y + demand Z := by
  rw [demand,Catalogue.amount_combine]
  simp only [combine,List.length_append,demand]
  omega

theorem counts_fit (h : Catalogue.amount Y + Catalogue.amount Z ≤ N)
    (hg : Y.2.length+Z.2.length ≤ N) : SpaceFor Y Z N := by
  unfold Catalogue.amount at h
  exact ⟨by omega,hg,by omega⟩

theorem Legal.output (h : Legal C r A c) :
    Catalogue.amount (C.children c).partialOut ≤ c.todo.length ∧
    (C.children c).partialOut.2.length ≤ c.todo.length := by
  have he := Catalogue.fork_length C.small h.ready.records C.tags
  refine ⟨?_,?_⟩
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans_eq he)
  · change ((C.groups c).map (List.map (DSA.Machine.Boxing.item C.X C.tag))).length ≤ _
    rw [List.length_map]
    unfold Config.groups splitCohort
    simp only [List.length_map]
    apply (List.dedup_sublist _).length_le.trans
    rw [List.length_map]
    exact (List.filter_sublist.length_le).trans (List.filter_sublist.length_le)

theorem Legal.balanced (h : Legal C r A c) :
    (C.children c).partialOut.2.length + (C.children c).left.todo.length +
      (C.children c).right.todo.length ≤ c.todo.length := by
  have he := Catalogue.fork_length C.small h.ready.records C.tags
  have hn : (C.children c).partialOut.2.length ≤ (C.batch c).length := by
    change ((C.groups c).map (List.map (DSA.Machine.Boxing.item C.X C.tag))).length ≤ _
    rw [List.length_map]
    unfold Config.groups splitCohort
    simp only [List.length_map]
    apply (List.dedup_sublist _).length_le.trans
    rw [List.length_map]
    exact List.filter_sublist.length_le
  have hb : (C.batch c).length = Catalogue.amount (C.children c).partialOut :=
    h.volume.symm.trans (Catalogue.amount_answer C.X C.tag (C.residual c) (C.groups c)
      (C.table c).row).symm
  exact (Nat.add_le_add_right (Nat.add_le_add_right (hn.trans_eq hb) _) _).trans_eq he

theorem Legal.child_lengths (h : Legal C r A c) :
    Catalogue.amount (C.children c).partialOut + (C.children c).left.todo.length +
      (C.children c).right.todo.length = c.todo.length :=
  Catalogue.fork_length C.small h.ready.records C.tags

theorem Finished.chunk (hf : Finished C c m) :
    Chunk (C.children c).partialOut m :=
  Grouping.chunk hf.jobs.groups (fun i hi => hf.rows i (List.mem_append.mpr (.inr hi)))

end DSA.RAM.Grouping
