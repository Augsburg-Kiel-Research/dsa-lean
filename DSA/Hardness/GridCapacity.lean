/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Framed

@[expose] public section

/-!
## A common capacity interface for disjoint rooms

Only the bounds on total inside and outside height are needed by
the tests. No global spacing or strip shape is assumed here.
-/

namespace DSA.Hardness.Grid
open Finset Prefix

variable {I : Type} [Fintype I]

structure Capacity (S : Prefix I) (y : I → ℕ) (A : Finset ℕ) (m D w : ℕ) : Prop where
  size : A.card ≤ m
  apart : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p+w ≤ q ∨ q+w ≤ p
  inner : ∀ t : ℕ, ∀ p : ↥A, (∑ i ∈ within (S.input.live t) y w p, S.height i) ≤ w
  outer : ∀ t : ℕ, (∑ i ∈ beyond (S.input.live t) y w A, S.height i) ≤ (m-A.card)*w+D

namespace Capacity
variable {S : Prefix I} {m D w : ℕ} {A : Finset ℕ} {y : I → ℕ} (h : Capacity S y A m D w)
include h

theorem partition_sum (s : Finset I) (v : I → ℕ) :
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
      have := h.apart q.val q.property p.val p.property (fun e => ne (Subtype.ext e))
      omega
    · exact fun hn => (hn (mem_univ p)).elim

theorem partition_card (s : Finset I) :
    (∑ p : ↥A, (within s y w p).card) + (beyond s y w A).card = s.card := by
  simpa using h.partition_sum s (fun _ => 1)

theorem disjoint (r p : ↥A) (hn : r ≠ p) :
    Disjoint (within univ y w r) (within univ y w p) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  rcases h.apart _ r.property _ p.property (fun e => hn (Subtype.ext e)) with ha | ha <;> omega

omit h in
theorem present (t : ℕ) (p : ↥A) :
    S.present (within univ y w p) t = within (S.input.live t) y w p := by
  ext i
  simp [within]

end Capacity
end DSA.Hardness.Grid
