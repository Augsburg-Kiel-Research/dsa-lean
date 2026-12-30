/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationWidth

@[expose] public section

/-!
# Directed reachability of address intervals

Restricting to a ball preserves short paths into that ball. Deleting
a set containing the starts leaves short paths from its out-neighbors.
-/
namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

def next (F A : Finset Seg) := F.filter fun J => ∃ I ∈ A, arc I J

def ball (F S : Finset Seg) : ℕ → Finset Seg
  | 0 => S
  | k+1 => ball F S k ∪ next F (ball F S k)

variable {F S A : Finset Seg} {i j r : ℕ} {I J : Seg}

theorem mem_next : J ∈ next F A ↔ J ∈ F ∧ ∃ I ∈ A, arc I J := mem_filter

theorem ball_mono (h : i ≤ j) : ball F S i ⊆ ball F S j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => rw [ball]; exact ih.trans subset_union_left

theorem ball_start (F S : Finset Seg) (i : ℕ) : S ⊆ ball F S i :=
  ball_mono (Nat.zero_le i)

theorem ball_sub (h : S ⊆ F) (i : ℕ) : ball F S i ⊆ F := by
  induction i with
  | zero => exact h
  | succ k ih => rw [ball]; exact union_subset ih (filter_subset _ _)

theorem grow (h : I ∈ ball F S i) (hj : J ∈ F) (he : arc I J) : J ∈ ball F S (i+1) :=
  mem_union_right _ (mem_next.mpr ⟨hj,I,h,he⟩)

theorem root (h : J ∈ ball F S r) : ∃ I ∈ S, J ∈ ball F {I} r := by
  induction r generalizing J with
  | zero => exact ⟨J,h,mem_singleton_self _⟩
  | succ k ih =>
    rw [ball] at h
    rcases mem_union.mp h with ha|ha
    · obtain ⟨I,hi,hu⟩ := ih ha
      exact ⟨I,hi,ball_mono (Nat.le_succ k) hu⟩
    · obtain ⟨hj,K,hk,he⟩ := mem_next.mp ha
      obtain ⟨I,hi,hu⟩ := ih hk
      exact ⟨I,hi,grow hu hj he⟩

theorem internal (h : ball F S i ⊆ A) : ball F S i ⊆ ball A S i := by
  induction i with
  | zero => exact Subset.rfl
  | succ k ih =>
    have hh := ih ((ball_mono (Nat.le_succ k)).trans h)
    intro J hj
    have hu := h hj
    rw [ball] at hj
    rcases mem_union.mp hj with ha|ha
    · exact ball_mono (Nat.le_succ k) (hh ha)
    · obtain ⟨_,K,hk,he⟩ := mem_next.mp ha
      exact grow (hh hk) hu he

theorem last_exit (hs : S ⊆ A) (r : ℕ) :
    ball F S r \ A ⊆ ball (F \ A) (next (F \ A) A) r := by
  induction r with
  | zero =>
    intro J hj
    obtain ⟨hj,ha⟩ := mem_sdiff.mp hj
    exact (ha (hs hj)).elim
  | succ k ih =>
    intro J hj
    obtain ⟨hj,ha⟩ := mem_sdiff.mp hj
    rw [ball] at hj
    rcases mem_union.mp hj with hu|hu
    · exact ball_mono (Nat.le_succ k) (ih (mem_sdiff.mpr ⟨hu,ha⟩))
    obtain ⟨hj,K,hk,he⟩ := mem_next.mp hu
    have hv := mem_sdiff.mpr ⟨hj,ha⟩
    by_cases hc : K ∈ A
    · exact ball_start _ _ _ (mem_next.mpr ⟨hv,K,hc,he⟩)
    · exact grow (ih (mem_sdiff.mpr ⟨hk,hc⟩)) hv he

theorem outdegree {L U : ℚ} {q : ℕ} (h : Valid F L U q) (A : Finset Seg) :
    (next F A).card ≤ A.card*(2*q) := by
  let G (x : ℚ) := F.filter fun I => covers I x
  let N (I : Seg) := G I.1 ∪ G I.2
  have he : next F A ⊆ A.biUnion N := by
    intro J hj
    obtain ⟨hj,I,hi,ha⟩ := mem_next.mp hj
    refine mem_biUnion.mpr ⟨I,hi,?_⟩
    rcases ha with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,ha.1.le,ha.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,ha.1.le,ha.2⟩)
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := A) (f := fun i => (N i).card) (g := fun _ => 2*q)
    fun I _ => (card_union_le _ _).trans ((Nat.add_le_add (h.2 I.1) (h.2 I.2)).trans_eq
      (two_mul q).symm)

end
end DSA.Project
