/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Blue
public import DSA.Hardness.Decode

@[expose] public section

/-!
# Partitioning the requests of a checkpoint

A request is assigned by its bottom address. The exact rooms are
disjoint, so every request belongs to one room or to the outside.
The partition identities apply to arbitrary weights. We use them
both for request counts and for total heights.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {H w : ℕ} {B A : Finset ℕ} {I : Type}

def within (s : Finset I) (y : I → ℕ) (w : ℕ) (p : ↥A) : Finset I :=
  s.filter (fun i => p.val ≤ y i ∧ y i < p.val+w)

def beyond (s : Finset I) (y : I → ℕ) (w : ℕ) (A : Finset ℕ) : Finset I :=
  s.filter (fun i => ∀ p : ↥A, ¬ (p.val ≤ y i ∧ y i < p.val+w))

theorem Gaps.partition_sum (g : Gaps H w B A) (s : Finset I) (y v : I → ℕ) :
    (∑ p : ↥A, ∑ i ∈ within s y w p, v i) + (∑ i ∈ beyond s y w A, v i) =
      ∑ i ∈ s, v i := by
  simp only [within, beyond, sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases out : ∀ p : ↥A, ¬ (p.val ≤ y i ∧ y i < p.val+w)
  · rw [ite_eq_left out]
    simp [out]
  · rw [ite_eq_right out, Nat.add_zero]
    push Not at out
    obtain ⟨p,hp⟩ := out
    rw [sum_eq_single p, ite_eq_left hp]
    · intro q _ ne
      apply ite_eq_right
      have := g.apart q.val q.property p.val p.property (fun e => ne (Subtype.ext e))
      omega
    · exact fun hn => (hn (mem_univ p)).elim

theorem Gaps.partition_card (g : Gaps H w B A) (s : Finset I) (y : I → ℕ) :
    (∑ p : ↥A, (within s y w p).card) + (beyond s y w A).card = s.card := by
  simpa using g.partition_sum s y (fun _ => 1)

/-- Enumerate each request in the set exactly once, retaining its
height and the lower bound required by the counting argument. -/
noncomputable def packet (s : Finset I) (v : I → ℕ) {U : ℕ}
    (hl : ∀ i ∈ s, U - 1 ≤ v i) : Decode.Batch U where
  count := s.card
  height k := v (s.equivFin.symm k).val
  lower k := hl _ (s.equivFin.symm k).property

theorem packet_count (s : Finset I) (v : I → ℕ) {U : ℕ}
    (hl : ∀ i ∈ s, U - 1 ≤ v i) : (packet s v hl).count = s.card := rfl

theorem packet_load (s : Finset I) (v : I → ℕ) {U : ℕ}
    (hl : ∀ i ∈ s, U - 1 ≤ v i) : (packet s v hl).load = ∑ i ∈ s, v i :=
  (s.equivFin.symm.sum_comp (fun i : ↥s => v i.val)).trans (sum_attach s v)

end DSA.Hardness.Prefix
