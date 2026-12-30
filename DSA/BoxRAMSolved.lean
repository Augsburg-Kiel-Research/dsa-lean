/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPartitions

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

structure Solved (X : Instance ℕ) (b s M : ℕ) (A : Finset ℕ) (f : ℕ → ℕ)
    (xs : List ℕ) (v : Output ℕ) : Prop where
  valid : Works X b s (budget (b*s*s)) A f xs v
  rows : ∀ i ∈ A ∪ v.1.residual.toFinset, v.2 i < M + 3*budget (b*s*s)

theorem Solved.merge (h : Solved X b s M A f' xs v) (h' : Solved X b s M A f' ys w)
    (hp : (xs++ys).Perm zs) (hd : ∀ i ∈ xs, ∀ j ∈ ys, ¬ X.Meet i j) :
    Solved X b s M A f' zs (sibling A v w) := by
  refine ⟨Box.Algorithm.sibling_spec h.valid h'.valid hp hd,?_⟩
  intro i hi
  simp only [sibling,Box.Cohort.join,List.toFinset_append] at hi
  change combineRows _ _ _ _ i < _
  dsimp only [combineRows]
  split
  · exact h.rows _ (by assumption)
  · apply h'.rows
    simp only [Finset.mem_union] at *
    tauto

theorem Solved.count (h : Solved X b s M A f' xs v) : amount v.1 = xs.length :=
  amount_correct h.valid.1

theorem Solved.short (h : Solved X b s M A f' xs v) : v.1.ordinary.length ≤ xs.length := by
  have hh (gs : List (List ℕ)) (hs : Box.Sized b gs) : gs.length ≤ gs.flatten.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have := (hs _ List.mem_cons_self).1
      have := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
      rw [List.length_cons,List.flatten_cons,List.length_append]
      omega
  have := hh _ h.valid.1.sized
  have he := h.count
  unfold amount at he
  omega

def PartialSolution (X : Instance ℕ) (b s M : ℕ) (F : Task) (k : ℕ) (v : Output ℕ) :=
  let p := F.node X b s
  Solved X b s M p.carry p.color (F.handled X b s k) v

def combined (F : Task) (X : Instance ℕ) (b s : ℕ) (v : Output ℕ) : Output ℕ :=
  ((F.node X b s).group.join v.1,v.2)

def Complete (X : Instance ℕ) (b s M : ℕ) (F : Task) (v : Output ℕ) :=
  Solved X b s M F.old.toFinset F.color F.jobs v

theorem initial_solution (h : Scope W n b s M (d+1) a X F) :
    PartialSolution X b s M F ((F.node X b s).marks.length+1) (empty (F.node X b s).color) := by
  simp only [PartialSolution,Task.initial_handled]
  refine ⟨Box.Algorithm.empty_spec h.spec.low,?_⟩
  simpa [empty] using h.next_bound

theorem combined_empty (F : Task) (X : Instance ℕ) (b s : ℕ) :
    combined F X b s (empty (F.node X b s).color) = F.first X b s := by
  simp [combined,empty,Task.first,Box.Cohort.join]

theorem final_solution (h : Scope W n b s M (d+1) a X F)
    (hv : PartialSolution X b s M F 0 v) :
    Complete X b s M F (combined F X b s v) := by
  let p := F.node X b s
  simp only [PartialSolution,Task.final_handled] at hv
  have he : F.old.toFinset ∪ (p.group.join v.1).residual.toFinset =
      p.carry ∪ v.1.residual.toFinset := by
    rw [Box.Cohort.join,List.toFinset_append,← Finset.union_assoc];rfl
  change Solved X b s M F.old.toFinset F.color F.jobs (p.group.join v.1,v.2)
  refine ⟨⟨h.spec.correct.join hv.valid.1 (List.filter_append_perm _ _),?_,?_⟩,?_⟩
  · dsimp only
    rw [he]
    exact hv.valid.2.1
  · intro i hi
    have hh : i ∈ p.carry := Finset.mem_union_left _ hi
    exact (hv.valid.2.2 i hh).trans (h.spec.agrees _ hi)
  · dsimp only
    rw [he]
    exact hv.rows

theorem partial_count (h : Scope W n b s M d a X F)
    (hv : PartialSolution X b s M F k v) :
    amount (combined F X b s v).1 + (F.waiting X b s k).length = F.jobs.length := by
  have hp := (F.partition X b s k).length_eq
  rw [List.length_append] at hp
  unfold PartialSolution at hv
  dsimp only [combined]
  rw [amount_join,hv.count,add_assoc,hp,h.part_count]

theorem combined_short (h : Scope W n b s M d a X F)
    (hv : PartialSolution X b s M F k v) :
    (combined F X b s v).1.ordinary.length ≤ amount (combined F X b s v).1 := by
  have hh : Box.Sized b (F.node X b s).group.ordinary := h.spec.correct.sized
  have hl (gs : List (List ℕ)) (hs : Box.Sized b gs) : gs.length ≤ gs.flatten.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have := (hs _ List.mem_cons_self).1
      have := ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
      rw [List.length_cons,List.flatten_cons,List.length_append]
      omega
  apply le_trans _ (Nat.le_add_left _ _)
  apply hl
  intro g hg
  exact (List.mem_append.mp hg).elim (hh g) (hv.valid.1.sized g)

end DSA.RAM.UnitHeap
