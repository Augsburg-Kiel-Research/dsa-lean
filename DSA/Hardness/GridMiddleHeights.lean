/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridMiddleSpec
public import DSA.Hardness.HeightsReduction

@[expose] public section

/-!
# Distinct heights of the grid middle

There is only one initial height. Each round contributes at most five
heights, independent of the number of roots.
-/

namespace DSA.Hardness.Grid
open Finset
open Spacing.Division (size)

variable (R : Type) [Fintype R] {b : ℕ}

theorem init_heights (hb : 0 < b) : (init R hb).P.heights ⊆ {7*b} := by
  intro x hx
  obtain ⟨j,rfl⟩ := Prefix.mem_heights.mp hx
  exact mem_singleton.mpr rfl

theorem grow_heights {J : Type} [Fintype J] (P : Prefix J) (hb : 0 < b) :
    (P.extend hb).heights ⊆ P.heights ∪ ({3,4,7,10,11} : Finset ℕ).image (· * b) := by
  intro x hx
  obtain ⟨j,rfl⟩ := Prefix.mem_heights.mp hx
  apply mem_union.mpr
  rcases j with j | ⟨j,⟨k,hk⟩⟩
  · exact .inl (Prefix.mem_heights.mpr ⟨j,rfl⟩)
  · right
    refine mem_image.mpr ⟨size k,?_,rfl⟩
    cases k <;> first | contradiction | decide

theorem build_distinct (d : ℕ) (hb : 0 < b) : (build R d b hb).P.heights.card ≤ 5*d+1 := by
  induction d generalizing b with
  | zero => exact card_le_card (init_heights R hb)
  | succ d ih =>
    let u := build R d (3*b) (by omega)
    refine (card_le_card (grow_heights u.P hb)).trans ((card_union_le _ _).trans ?_)
    rw [show 5*(d+1)+1 = 5*d+1+5 by omega]
    exact Nat.add_le_add (ih (by omega)) (card_image_le.trans (by decide))

theorem middle_distinct {I : Type} [Fintype I] (d : ℕ) (hb : 0 < b) (S : Prefix I) :
    (middle R d b hb S).heights.card ≤ 5*d+1+S.heights.card := by
  rw [middle, Prefix.splice_heights]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (build_distinct R d hb) _)

theorem build_min (d : ℕ) (hb : 0 < b) (j : (build R d b hb).J) :
    3*b ≤ (build R d b hb).P.height j := by
  induction d generalizing b with
  | zero =>
    change 3*b ≤ 7*b
    omega
  | succ d ih =>
    let u := build R d (3*b) (by omega)
    change u.P.Next at j
    rcases j with j | ⟨j,⟨k,hk⟩⟩
    · exact le_trans (by omega : 3*b ≤ 3*(3*b)) (ih (by omega) j)
    · change 3*b ≤ size k*b
      exact Nat.mul_le_mul_right _ (by cases k <;> decide)

end DSA.Hardness.Grid
