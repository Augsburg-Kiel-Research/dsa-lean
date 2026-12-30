/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSolved

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

theorem child_scope (h : Scope W n b s M (d+1) a X F)
    (hv : PartialSolution X b s M F (k+1) v) :
    Scope W n b s M d (a+(combined F X b s v).1.ordinary.length) X
      (F.child X b s (F.gap X b s k)) := by
  apply h.next (F.child_gap _ _ _ _)
  have := partial_count h hv
  have := combined_short h hv
  have := F.waiting_next X b s k
  have := h.number
  omega

theorem child_solution (hw : Complete X b s M (F.child X b s zs) w) :
    Solved X b s M (F.node X b s).carry (F.node X b s).color zs w := by
  simp only [Complete,Task.child,Scope.next_set] at hw
  exact hw

theorem skip_solution (hv : PartialSolution X b s M F (k+1) v)
    (hz : F.gap X b s k = []) : PartialSolution X b s M F k v := by
  have he : F.handled X b s (k+1) = F.handled X b s k := by
    have hh := (F.handled_next X b s k).length_eq
    rw [hz,List.append_nil] at hh
    refine List.Sublist.eq_of_length ?_ hh
    let p := fun i => decide (k+1 ≤ F.rank X b s i)
    have h' : (F.handled X b s k).filter p = F.handled X b s (k+1) := by
      unfold Task.handled
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      simp [p];omega
    rw [← h']
    exact List.filter_sublist
  simp only [PartialSolution,he] at hv
  exact hv

theorem joint_solution (h : Scope W n b s M d a X F)
    (hv : PartialSolution X b s M F (k+1) v)
    (hw : Complete X b s M (F.child X b s (F.gap X b s k)) w) :
    let u := sibling (F.node X b s).carry v w
    PartialSolution X b s M F k u ∧
    (∀ i ∈ (combined F X b s v).1.residual, u.2 i = v.2 i) ∧
    (∀ i ∈ w.1.residual, u.2 i = w.2 i) ∧
    amount (combined F X b s v).1 + amount w.1 ≤ F.jobs.length := by
  let p := F.node X b s
  have hw' := child_solution hw
  have hj := hv.merge hw' (F.handled_next X b s k) (Task.disjoint h k)
  refine ⟨hj,?_,?_,?_⟩
  · intro i hi
    have hh : i ∈ p.carry ∪ v.1.residual.toFinset := by
      rcases List.mem_append.mp hi with hi|hi
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hi)
    exact ite_eq_left hh
  · intro i hi
    change combineRows p.carry v.1.residual.toFinset v.2 w.2 i = w.2 i
    dsimp only [combineRows]
    split
    · rename_i he
      rcases Finset.mem_union.mp he with hi'|hi'
      · exact (hv.valid.2.2 i hi').trans (hw'.valid.2.2 i hi').symm
      · have hh := Task.disjoint h k i (hv.valid.1.residual_mem (List.mem_toFinset.mp hi'))
          i (hw'.valid.1.residual_mem hi)
        exact False.elim (hh (X.meet_of_active (X.active_start i) (X.active_start i)))
    · rfl
  · have := hw'.count
    have := partial_count h hv
    have := F.waiting_next X b s k
    omega

theorem combine_group (F : Task) (X : Instance ℕ) (b s : ℕ) (v w : Output ℕ) :
    ((combined F X b s v).1.join w.1,(sibling (F.node X b s).carry v w).2) =
      combined F X b s (sibling (F.node X b s).carry v w) := by
  simp [combined,sibling,Dispatch.join_assoc]

end DSA.RAM.UnitHeap
