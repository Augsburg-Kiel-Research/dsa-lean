/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeSpec
public import DSA.Hardness.GridBand

@[expose] public section

/-!
# Snapshot data for a long phase

The stationary cells comprise the grid walls and the requests of the
other color. The set of starts of each type includes exterior jobs,
even when the chambers under observation exclude their positions.
-/

namespace DSA.Hardness.Arity
open Finset Spacing
open Head.Timed (atTime)

variable {ι : Type} {H r a D : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}

def cells (X : Finset ℕ) (w : ℕ) := X.biUnion (fun x => Ico x (x+w))

theorem mem_cells {x w : ℕ} {X : Finset ℕ} :
    x ∈ cells X w ↔ ∃ z ∈ X, z ≤ x ∧ x < z+w := by
  simp only [cells,mem_biUnion,mem_Ico]

def busy (row : Piece r → Finset ℕ) (a t : ℕ) :=
  (atTime (iters r+1) t).biUnion fun p => cells (row p) (units p*a)

theorem mem_busy {row : Piece r → Finset ℕ} {z t : ℕ} :
    z ∈ busy row a t ↔ ∃ p ∈ atTime (iters r+1) t, ∃ x ∈ row p, x ≤ z ∧ z < x+units p*a := by
  simp only [busy,mem_biUnion,mem_cells]

structure Phase (B : Grid.Band ι H) (r a D : ℕ) (blocked source : Finset ℕ) where
  row : Piece r → Finset ℕ
  row_card : ∀ p, (row p).card ≤ source.card
  old_top : ∀ x ∈ source, x+21*(r*a) ≤ H
  old_cut : ∀ i, ∀ x ∈ source, (B.c i).cut x (21*(r*a))
  old_free : ∀ x ∈ source, ∀ z ∈ Ico x (x+21*(r*a)), z ∉ B.walls ∪ blocked
  old_apart : ∀ x ∈ source, ∀ y ∈ source, x ≠ y → Separate x (21*(r*a)) y (21*(r*a))
  top : ∀ p, ∀ x ∈ row p, x+units p*a ≤ H
  cut : ∀ i p, ∀ x ∈ row p, (B.c i).cut x (units p*a)
  free : ∀ p, ∀ x ∈ row p, ∀ z ∈ Ico x (x+units p*a), z ∉ B.walls ∪ blocked
  apart : ∀ t, t ≤ 5*(iters r+1) →
    ∀ p ∈ atTime (iters r+1) t, ∀ q ∈ atTime (iters r+1) t,
    ∀ x ∈ row p, ∀ y ∈ row q, x ≠ y ∨ p ≠ q → Separate x (units p*a) y (units q*a)
  holes : ℕ → Finset ℕ
  holes_zero : holes 0 = range H \ (B.walls ∪ (blocked ∪ cells source (21*(r*a))))
  holes_succ : ∀ t, t ≤ 5*(iters r+1) →
    holes (1+t) = range H \ (B.walls ∪ (blocked ∪ busy row a t))
  holes_card : ∀ t, t ≤ span r → (holes t).card = D

namespace Phase
variable (P : Phase B r a D blocked source)

/-- Relative color: true for a child of its parent's color. -/
def output (c : Bool) :=
  (univ.filter (fun p : End r => color true p.val = c)).biUnion fun p => P.row p.val

theorem mem_output {c : Bool} {x : ℕ} :
    x ∈ P.output c ↔ ∃ p : End r, color true p.val = c ∧ x ∈ P.row p.val := by
  simp [output]

theorem mem_outputs {x : ℕ} :
    x ∈ P.output true ∪ P.output false ↔ ∃ p : End r, x ∈ P.row p.val := by
  rw [mem_union,P.mem_output,P.mem_output]
  constructor
  · rintro (⟨p,_,h⟩|⟨p,_,h⟩) <;> exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    cases e : color true p.val
    · exact .inr ⟨p,e,h⟩
    · exact .inl ⟨p,e,h⟩

end Phase

end DSA.Hardness.Arity
