/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Line

@[expose] public section

/-!
# Expanding marked parents

The three children of parent p have proof indices 3p, 3p+1 and 3p+2,
in increasing address order. Parents from different runs can occur in
any order. Consecutive indices across a parent boundary need only the
last child of one parent and the first child of the next to be neighbors.
-/

namespace DSA.Hardness.Spacing.Line
open Finset Trimming

variable {H w N : ℕ} (s : Line H w) (A : Finset ℕ) (x y z : ℕ → ℕ)

private def expanded (i : ℕ) : ℕ :=
  if i%3 = 0 then x (i/3) else if i%3 = 1 then y (i/3) else z (i/3)

private theorem at_first (p : ℕ) : expanded x y z (3*p) = x p := by
  unfold expanded
  rw [show (3*p)%3 = 0 by omega, show 3*p/3 = p by omega]
  rfl

private theorem at_middle (p : ℕ) : expanded x y z (3*p+1) = y p := by
  unfold expanded
  rw [show (3*p+1)%3 = 1 by omega, show (3*p+1)/3 = p by omega]
  rfl

private theorem at_last (p : ℕ) : expanded x y z (3*p+2) = z p := by
  unfold expanded
  rw [show (3*p+2)%3 = 2 by omega, show (3*p+2)/3 = p by omega]
  rfl

private theorem parent_of {i : ℕ} (hi : i ∈ children A) :
    ∃ p ∈ A, i = 3*p ∨ i = 3*p+1 ∨ i = 3*p+2 := by
  obtain ⟨p,hp,e⟩ := mem_biUnion.mp hi
  have := mem_Ico.mp e
  exact ⟨p,hp,by omega⟩

private theorem in_block {i p : ℕ} (h : i = 3*p ∨ i = 3*p+1 ∨ i = 3*p+2) :
    expanded x y z i ∈ ({x p, y p, z p} : Finset ℕ) := by
  rcases h with rfl | rfl | rfl <;> simp [at_first, at_middle, at_last]

/-- Assemble the children of the retained parents into the next marking.
Only the two original extremes can give protected endpoints. -/
theorem expand (sub : A ⊆ range N) (odd : N%2 = 1)
    (chain : ∀ p ∈ A, s.Next (x p) (y p) ∧ s.Next (y p) (z p))
    (red : ∀ p ∈ A, p%2 = 0 → x p ∈ s.red ∧ y p ∈ s.blue ∧ z p ∈ s.red)
    (blue : ∀ p ∈ A, p%2 = 1 → x p ∈ s.blue ∧ y p ∈ s.red ∧ z p ∈ s.blue)
    (apart : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      Disjoint ({x p, y p, z p} : Finset ℕ) {x q, y q, z q})
    (across : ∀ p ∈ A, p+1 ∈ A → s.Next (z p) (x (p+1)))
    (left : 0 ∈ A → ∀ t ∈ s.all, x 0 ≤ t)
    (right : N-1 ∈ A → ∀ t ∈ s.all, t ≤ z (N-1)) :
    ∃ d : s.Mark (3*N), d.kept = children A := by
  refine ⟨⟨children A, expanded x y z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro i hi
    obtain ⟨p,hp,e⟩ := parent_of A hi
    have := mem_range.mp (sub hp)
    exact mem_range.mpr (by omega)
  · intro i hi j hj eq
    obtain ⟨p,hp,ei⟩ := parent_of A hi
    obtain ⟨q,hq,ej⟩ := parent_of A hj
    have same : p = q := by
      by_contra ne
      have hh := in_block x y z ei
      rw [eq] at hh
      exact disjoint_left.mp (apart p hp q hq ne) hh (in_block x y z ej)
    subst q
    have hxy := (chain p hp).1.1
    have hyz := (chain p hp).2.1
    have := s.pos
    rcases ei with rfl | rfl | rfl <;> rcases ej with rfl | rfl | rfl <;>
      simp only [at_first, at_middle, at_last] at eq <;> omega
  · intro i hi he
    obtain ⟨p,hp,rfl | rfl | rfl⟩ := parent_of A hi
    · rw [at_first]
      exact (red p hp (by omega)).1
    · rw [at_middle]
      exact (blue p hp (by omega)).2.1
    · rw [at_last]
      exact (red p hp (by omega)).2.2
  · intro i hi he
    obtain ⟨p,hp,rfl | rfl | rfl⟩ := parent_of A hi
    · rw [at_first]
      exact (blue p hp (by omega)).1
    · rw [at_middle]
      exact (red p hp (by omega)).2.1
    · rw [at_last]
      exact (blue p hp (by omega)).2.2
  · intro i hi hj
    obtain ⟨p,hp,rfl | rfl | rfl⟩ := parent_of A hi
    · rw [at_first, at_middle]
      exact (chain p hp).1
    · rw [at_middle, at_last]
      exact (chain p hp).2
    · obtain ⟨q,hq,e⟩ := parent_of A hj
      have qp : q = p+1 := by omega
      rw [at_last, show 3*p+2+1 = 3*(p+1) by omega, at_first]
      exact across p hp (qp ▸ hq)
  · intro hi
    obtain ⟨p,hp,e⟩ := parent_of A hi
    have hz : p = 0 := by omega
    exact left (hz ▸ hp)
  · intro hi
    obtain ⟨p,hp,e⟩ := parent_of A hi
    have hq : p = N-1 := by omega
    rw [show 3*N-1 = 3*(N-1)+2 by omega, at_last]
    exact right (hq ▸ hp)

end DSA.Hardness.Spacing.Line
