/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Eligible
public import DSA.Hardness.Window

@[expose] public section

/-!
# Consecutive alternating portions of a snapshot

The list positions are proof indices. Only adjacent indices must
correspond to consecutive jobs. Index zero and the last index, when
retained, are the two protected positions. Even indices are red.
-/

namespace DSA.Hardness.Spacing
open Finset

structure Line (H w : ℕ) where
  red : Finset ℕ
  blue : Finset ℕ
  pos : 0 < w
  colors : Disjoint red blue
  top : ∀ x ∈ red ∪ blue, x+w ≤ H
  apart : ∀ x ∈ red ∪ blue, ∀ y ∈ red ∪ blue, x ≠ y → Separate x w y w

variable {H w N a : ℕ}

namespace Line
variable (s : Line H w)

def all : Finset ℕ := s.red ∪ s.blue

def Next (x y : ℕ) : Prop :=
  x+w ≤ y ∧ ∀ z ∈ s.all, z ≤ x ∨ y ≤ z

structure Mark (N : ℕ) where
  kept : Finset ℕ
  x : ℕ → ℕ
  limit : kept ⊆ range N
  inj : Set.InjOn x ↑kept
  red : ∀ p ∈ kept, p%2 = 0 → x p ∈ s.red
  blue : ∀ p ∈ kept, p%2 = 1 → x p ∈ s.blue
  adj : ∀ p ∈ kept, p+1 ∈ kept → s.Next (x p) (x (p+1))
  left : 0 ∈ kept → ∀ z ∈ s.all, x 0 ≤ z
  right : N-1 ∈ kept → ∀ z ∈ s.all, z ≤ x (N-1)

variable {s}

theorem Mark.mem (d : s.Mark N) {p : ℕ} (hp : p ∈ d.kept) : d.x p ∈ s.all := by
  by_cases he : p%2 = 0
  · exact mem_union_left _ (d.red p hp he)
  · exact mem_union_right _ (d.blue p hp (by omega))

theorem tight {x y : ℕ} (hx : x ∈ s.all) (hy : y ∈ s.all)
    (le : x+w ≤ y) (lt : y < x+2*w) : s.Next x y := by
  refine ⟨le,fun z hz => ?_⟩
  by_contra! h
  have := s.apart x hx z hz (by omega)
  have := s.apart y hy z hz (by omega)
  unfold Separate at *
  omega

end Line
end DSA.Hardness.Spacing
