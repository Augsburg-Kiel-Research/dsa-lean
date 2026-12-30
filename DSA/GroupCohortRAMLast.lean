/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMKey

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable [DecidableEq ι]

/-- The order of `List.dedup` is the order of the last occurrences.
The sort by key is stable, so a descending pass sees the last occurrence
of a key first. -/
def markOf (D : Data ι B) (k : ℕ) :=
  (D.xs.toFinset.filter (fun i => key D i = k)).sup (fun i => D.pos i + 1)

def mark (D : Data ι B) (i : ι) := markOf D (key D i)

theorem mark_ge {i : ι} (hi : i ∈ D.xs) : D.pos i + 1 ≤ mark D i :=
  Finset.le_sup (s := D.xs.toFinset.filter fun j => key D j = key D i) (f := fun i => D.pos i + 1) (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hi,rfl⟩)

theorem mark_hit {i : ι} (hi : i ∈ D.xs) :
    ∃ j ∈ D.xs, key D j = key D i ∧ mark D i = D.pos j + 1 := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup
    (D.xs.toFinset.filter fun j => key D j = key D i)
    ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,rfl⟩⟩ (fun j => D.pos j + 1)
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact ⟨j,List.mem_toFinset.mp hj,hj',he⟩

theorem mark_le {i : ι} (hi : i ∈ D.xs) : mark D i ≤ D.xs.length := by
  obtain ⟨j,hj,_,he⟩ := mark_hit hi
  rw [he]
  exact D.pos_lt hj

theorem mark_eq {i j : ι} (h : key D i = key D j) : mark D i = mark D j :=
  congrArg (markOf D) h

/-- In a descending scan, the previous key together with the recorded
position certifies that a new key is being seen for the first time. -/
structure Seen (D : Data ι B) (zs : List ι) (k p : ℕ) : Prop where
  bound : ∀ i ∈ zs, k ≤ key D i + 1
  fresh : (k = 0 ∧ zs = []) ∨ ∃ i ∈ zs, k = key D i + 1 ∧ p = mark D i

theorem Seen.step {i : ι} {ws : List ι} (h : Seen D zs k r)
    (hp : ys.Perm D.xs) (hs : ys.Pairwise (fun i j => By D (key D) j i))
    (he : ys = zs ++ i::ws) :
    Seen D (zs++[i]) (key D i + 1) (mark D i) ∧
      (if k = key D i + 1 then r else D.pos i + 1) = mark D i := by
  rw [he] at hp hs
  obtain ⟨_,hr,hl⟩ := List.pairwise_append.mp hs
  have ha (j : ι) (hj : j ∈ zs) : key D i ≤ key D j :=
    (hl j hj i List.mem_cons_self).elim le_of_lt (·.1.le)
  constructor
  · refine ⟨?_,.inr ⟨i,by simp,rfl,rfl⟩⟩
    intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · exact Nat.succ_le_succ (ha j hj)
    · rw [List.mem_singleton.mp hj]
  have hi : i ∈ D.xs := hp.mem_iff.mp (by simp)
  split
  next hk =>
    rcases h.fresh with ⟨hk',_⟩|⟨j,_,he',hr⟩
    · omega
    · exact hr.trans (mark_eq (by omega))
  next hk =>
    apply le_antisymm (mark_ge hi)
    obtain ⟨j,hj,he',hh⟩ := mark_hit hi
    rw [hh]
    rcases List.mem_append.mp (hp.mem_iff.mpr hj) with hj|hj
    · have hle := h.bound j hj
      rcases h.fresh with ⟨_,rfl⟩|⟨l,hl',hlk,_⟩
      · simp at hj
      · have := ha l hl'
        omega
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_rfl
    · rcases (List.pairwise_cons.mp hr).1 j hj with hlt|h'
      · omega
      · exact Nat.succ_le_succ h'.2.le

end DSA.RAM.Grouping.Cohort
