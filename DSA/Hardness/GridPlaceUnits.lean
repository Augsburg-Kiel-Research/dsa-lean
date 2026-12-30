/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridTime

@[expose] public section

/-!
## The intended array layout in units of wall height

The Euler ordering assigns two consecutive cells to each initial
block. A wall takes the outside position of its half-block, and a
request issued after the middle takes the inside position. The
final blocks straddle the original boundaries.
-/

namespace DSA.Hardness.Grid.Placement
open Spacing Three.Array.Tour

variable {u : ℕ}

def first (b : Block u) := 4*index b

def patch (c : Cell u) (isWall : Bool) :=
  2*half c + if right c = isWall then 1 else 0

def last (f : Long u) := 4*boundary f - 2

def outer (u : ℕ) (k : Bool) := if k then 4*(2*u^2)-2 else 0

theorem first_top (b : Block u) : first b + 4 ≤ 4*(2*u^2) := by
  have := index_lt b
  unfold first
  omega

theorem first_pair (b d : Block u) (ne : b ≠ d) :
    Separate (first b) 4 (first d) 4 := by
  have := index_inj.ne ne
  unfold first Separate
  omega

theorem patch_edges (c : Cell u) (k : Bool) :
    2*half c ≤ patch c k ∧ patch c k + 1 ≤ 2*(half c+1) := by
  unfold patch
  split <;> omega

theorem patch_top (c : Cell u) (k : Bool) :
    patch c k + 1 ≤ 4*(2*u^2) := by
  have := patch_edges c k
  have := half_lt c
  omega

theorem first_patch (b : Block u) (c : Cell u) (k : Bool) (ne : b.1 ≠ c.1) :
    Separate (first b) 4 (patch c k) 1 := by
  have diff : index b ≠ index (block c) :=
    fun e => ne ((congrArg Prod.fst (index_inj e)).trans (row c))
  have edges := patch_edges c k
  unfold half at edges
  unfold first Separate
  split at edges <;> omega

theorem patch_pair (c d : Cell u) (k l : Bool) (ne : c ≠ d ∨ k ≠ l) :
    Separate (patch c k) 1 (patch d l) 1 := by
  by_cases e : c = d
  · subst d
    unfold Separate patch
    cases right c <;> cases k <;> cases l <;> simp at ne ⊢
  · have := half_inj.ne e
    have := patch_edges c k
    have := patch_edges d l
    unfold Separate
    omega

theorem parent_wall (b : Block u) (c : Cell u) :
    Separate (4*index b+1) 2 (patch c true) 1 := by
  unfold Separate patch half
  cases right c <;> simp <;> omega

theorem last_top (f : Long u) : last f+4 ≤ 4*(2*u^2)-2 := by
  have := boundary_lt f
  have := boundary_pos f
  unfold last
  omega

theorem last_pair (f g : Long u) (ne : f ≠ g) :
    Separate (last f) 4 (last g) 4 := by
  have := boundary_inj.ne ne
  have := boundary_pos f
  have := boundary_pos g
  unfold last Separate
  omega

theorem patch_last (c : Cell u) (k : Bool) (f : Long u) (ne : c.2 ≠ f.val.1) :
    Separate (patch c k) 1 (last f) 4 := by
  have out : 2*boundary f > half c+1 ∨ half c > 2*boundary f := by
    by_contra! h
    exact ne (touches c f h.1 h.2)
  have := patch_edges c k
  have := boundary_pos f
  unfold Separate last
  omega

theorem outer_top (hu : 0 < u) (k : Bool) : outer u k + 2 ≤ 4*(2*u^2) := by
  have : 0 < u^2 := by positivity
  unfold outer
  split <;> omega

theorem outer_pair (hu : 0 < u) (k l : Bool) (ne : k ≠ l) :
    Separate (outer u k) 2 (outer u l) 2 := by
  have : 0 < u^2 := by positivity
  unfold Separate outer
  cases k <;> cases l <;> simp at ne ⊢ <;> omega

theorem last_outer (f : Long u) (k : Bool) :
    Separate (last f) 4 (outer u k) 2 := by
  have := last_top f
  have lower : 2 ≤ last f := by have := boundary_pos f; unfold last; omega
  unfold Separate outer
  split <;> omega

theorem patch_outer (c : Cell u) (k l : Bool) (ne : c.2.val ≠ 0) :
    Separate (patch c k) 1 (outer u l) 2 := by
  have inner : 0 < half c ∧ half c+1 < 2*(2*u^2) := by
    have := half_lt c
    by_contra h
    exact ne (outside c (by omega))
  have := patch_edges c k
  unfold Separate outer
  split <;> omega

theorem scale (a : ℕ) {x y h k : ℕ} (sep : Separate x h y k) :
    Separate (x*a) (h*a) (y*a) (k*a) := by
  unfold Separate
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Or.imp (Nat.mul_le_mul_right a) (Nat.mul_le_mul_right a) sep

theorem scale_top (a : ℕ) {x h H : ℕ} (top : x+h ≤ H) : x*a+h*a ≤ H*a := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ top

end DSA.Hardness.Grid.Placement
