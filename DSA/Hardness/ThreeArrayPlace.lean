/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayTour

@[expose] public section

/-!
## Addresses in the intended array placement

Number half-blocks in address order. Within a half-block the wall is
at the outside edge of its initial block. The two other jobs have
heights five and six, in that order. The same addresses serve both
the temporary jobs and the jobs issued just after the tests.
-/

namespace DSA.Hardness.Three.Array.Placement
open Spacing Tour

variable {u m : ℕ}

def piece (k : Bool) : Fin 3 := if k then 2 else 1

theorem piece_ne (k : Bool) : (0 : Fin 3) ≠ piece k := by cases k <;> decide

theorem piece_inj : Function.Injective piece := by
  intro i j
  cases i <;> cases j <;> decide

theorem piece_size (k : Bool) : small k = edgeSize (piece k) := by cases k <;> rfl

def rel (s : Bool) (k : Fin 3) :=
  if k = 0 then if s then 11 else 0
  else if k = 1 then if s then 0 else 5
  else if s then 5 else 10

def patch (c : Cell u) (k : Fin 3) := 16*half c + rel (right c) k

def first (b : Block u) := 32*index b

def last (b : Long u) := 32*boundary b-16

def outer (u : ℕ) (x : Bool × Fin 3) :=
  (if x.1 then 32*(2*u^2)-16 else 0) + 5*x.2.val

theorem patch_edges (c : Cell u) (k : Fin 3) :
    16*half c ≤ patch c k ∧ patch c k + edgeSize k ≤ 16*(half c+1) := by
  have fit : ∀ s i, rel s i + edgeSize i ≤ 16 := by decide
  have := fit (right c) k
  unfold patch
  omega

theorem patch_top (c : Cell u) (k : Fin 3) :
    patch c k + edgeSize k ≤ 32*(2*u^2) := by
  have := patch_edges c k
  have := half_lt c
  omega

theorem patch_pair (c d : Cell u) (i j : Fin 3) (ne : c ≠ d ∨ i ≠ j) :
    Separate (patch c i) (edgeSize i) (patch d j) (edgeSize j) := by
  by_cases e : c = d
  · subst d
    have parts : ∀ s i j, i ≠ j → rel s i + edgeSize i ≤ rel s j ∨
        rel s j + edgeSize j ≤ rel s i := by decide
    have := parts (right c) i j (ne.resolve_left (by simp))
    unfold patch Separate
    omega
  · have := half_inj.ne e
    have := patch_edges c i
    have := patch_edges d j
    unfold Separate
    omega

theorem first_top (b : Block u) : first b + 32 ≤ 32*(2*u^2) := by
  have := index_lt b
  unfold first
  omega

theorem first_pair (b b' : Block u) (ne : b ≠ b') :
    Separate (first b) 32 (first b') 32 := by
  have := index_inj.ne ne
  unfold first Separate
  omega

theorem first_patch (b : Block u) (c : Cell u) (k : Fin 3) (ne : b.1 ≠ c.1) :
    Separate (first b) 32 (patch c k) (edgeSize k) := by
  have diff : index b ≠ index (block c) :=
    fun e => ne ((congrArg Prod.fst (index_inj e)).trans (row c))
  have edges := patch_edges c k
  unfold half at edges
  unfold first Separate
  split at edges <;> omega

theorem last_top (b : Long u) : last b + 32 ≤ 32*(2*u^2)-16 := by
  have := boundary_lt b
  have := boundary_pos b
  unfold last
  omega

theorem last_pair (b b' : Long u) (ne : b ≠ b') :
    Separate (last b) 32 (last b') 32 := by
  have := boundary_inj.ne ne
  have := boundary_pos b
  have := boundary_pos b'
  unfold last Separate
  omega

theorem patch_last (c : Cell u) (k : Fin 3) (b : Long u) (ne : c.2 ≠ b.val.1) :
    Separate (patch c k) (edgeSize k) (last b) 32 := by
  have out : 2*boundary b > half c+1 ∨ half c > 2*boundary b := by
    by_contra! h
    exact ne (touches c b h.1 h.2)
  have := patch_edges c k
  have := boundary_pos b
  unfold Separate last
  omega

theorem outer_edges (u : ℕ) (x : Bool × Fin 3) :
    let b := if x.1 then 32*(2*u^2)-16 else 0
    b ≤ outer u x ∧ outer u x + edgeSize x.2 ≤ b+16 := by
  have bound : ∀ k : Fin 3, 5*k.val + edgeSize k ≤ 16 := by decide
  have := bound x.2
  unfold outer
  dsimp only
  omega

theorem outer_top (hu : 0 < u) (x : Bool × Fin 3) :
    outer u x + edgeSize x.2 ≤ 32*(2*u^2) := by
  have := outer_edges u x
  have : 0 < u^2 := by positivity
  dsimp only at *
  split_ifs at * <;> omega

theorem outer_pair (hu : 0 < u) (x y : Bool × Fin 3) (ne : x ≠ y) :
    Separate (outer u x) (edgeSize x.2) (outer u y) (edgeSize y.2) := by
  by_cases h : x.1 = y.1
  · have diff : x.2 ≠ y.2 := fun e => ne (Prod.ext h e)
    have parts : ∀ i j : Fin 3, i ≠ j → 5*i.val + edgeSize i ≤ 5*j.val ∨
        5*j.val + edgeSize j ≤ 5*i.val := by decide
    have := parts x.2 y.2 diff
    unfold outer Separate
    rw [h]
    omega
  · have ax := outer_edges u x
    have ay := outer_edges u y
    have : 0 < u^2 := by positivity
    unfold Separate
    cases hx : x.1 <;> cases hy : y.1 <;> simp [hx,hy] at h ax ay <;> omega

theorem last_outer (b : Long u) (x : Bool × Fin 3) :
    Separate (last b) 32 (outer u x) (edgeSize x.2) := by
  have := last_top b
  have lower : 16 ≤ last b := by have := boundary_pos b; unfold last; omega
  have := outer_edges u x
  unfold Separate
  dsimp only at *
  split_ifs at * <;> omega

theorem patch_outer (c : Cell u) (k : Fin 3) (x : Bool × Fin 3) (ne : c.2.val ≠ 0) :
    Separate (patch c k) (edgeSize k) (outer u x) (edgeSize x.2) := by
  have inner : 0 < half c ∧ half c+1 < 2*(2*u^2) := by
    have := half_lt c
    by_contra h
    exact ne (outside c (by omega))
  have := patch_edges c k
  have := outer_edges u x
  unfold Separate
  dsimp only at *
  split_ifs at * <;> omega

variable {I : Type} {S : Prefix I} (L : S.Layout m 22)

def room (i : I) := 32*(L.room i).val+5+L.offset i

theorem room_top (i : I) : room L i + S.height i ≤ 32*m := by
  have := L.inside i
  have := (L.room i).isLt
  unfold room
  omega

theorem room_wall (i : I) (c : Cell u) :
    Separate (room L i) (S.height i) (patch c 0) 5 := by
  have := L.inside i
  unfold Separate room patch half
  cases e : right c <;> simp [rel] <;> omega

theorem room_pair (i j : I) (ne : i ≠ j) (meet : S.input.Meet i j) :
    Separate (room L i) (S.height i) (room L j) (S.height j) := by
  have := L.inside i
  have := L.inside j
  unfold Separate room
  by_cases h : L.room i = L.room j
  · have := L.apart i j ne meet h
    unfold Separate at this
    omega
  · omega

end DSA.Hardness.Three.Array.Placement
