/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridMiddleHeights

@[expose] public section

/-!
# Exact height count for the middle tree

After changing the unit, old heights are multiples of three of
magnitude at least nine. They miss all five of the new coefficients.
-/

namespace DSA.Hardness.Grid
open Finset
open Spacing.Division (size)
open Spacing.Division.Kind

variable (R : Type) [Fintype R] {b : ℕ}

theorem build_multiple (d : ℕ) (hb : 0 < b) (j : (build R d b hb).J) :
    ∃ k, 3 ≤ k ∧ (build R d b hb).P.height j = k*b := by
  induction d generalizing b with
  | zero => exact ⟨7,by decide,rfl⟩
  | succ d ih =>
    let u := build R d (3*b) (by omega)
    change u.P.Next at j
    rcases j with j | ⟨j,⟨k,hk⟩⟩
    · obtain ⟨n,hn,he⟩ := ih (b := 3*b) (by omega) j
      exact ⟨n*3,by omega,he.trans (Nat.mul_assoc _ _ _).symm⟩
    · exact ⟨size k,by cases k <;> decide,rfl⟩

theorem grow_all {J : Type} [Fintype J] (P : Prefix J) (hb : 0 < b) (j : P.Last) :
    (P.extend hb).heights = P.heights ∪ ({3,4,7,10,11} : Finset ℕ).image (· * b) := by
  apply Subset.antisymm (grow_heights P hb)
  intro x hx
  apply Prefix.mem_heights.mpr
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i,hi⟩ := Prefix.mem_heights.mp hx
    exact ⟨.inl i,hi⟩
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inr (j,⟨three,by decide⟩),rfl⟩
    · exact ⟨.inr (j,⟨four,by decide⟩),rfl⟩
    · exact ⟨.inr (j,⟨first,by decide⟩),rfl⟩
    · exact ⟨.inr (j,⟨ten,by decide⟩),rfl⟩
    · exact ⟨.inr (j,⟨eleven,by decide⟩),rfl⟩

theorem build_distinct_exact (r : R) (d : ℕ) (hb : 0 < b) :
    (build R d b hb).P.heights.card = 5*d+1 := by
  induction d generalizing b with
  | zero =>
    have h : (init R hb).P.heights = {7*b} := by
      apply Subset.antisymm (init_heights R hb)
      exact singleton_subset_iff.mpr (Prefix.mem_heights.mpr ⟨r,rfl⟩)
    rw [build,h,card_singleton]
  | succ d ih =>
    let u := build R d (3*b) (by omega)
    have hpos : 0 < Fintype.card u.P.Last := by
      rw [show Fintype.card u.P.Last = Fintype.card R * 3^d from (specification R d _).terminals]
      exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨r⟩) (by positivity)
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
    have dis : Disjoint u.P.heights (({3,4,7,10,11} : Finset ℕ).image (· * b)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
      obtain ⟨k,hk,he⟩ := mem_image.mp hx'
      obtain ⟨n,hn,eq⟩ := build_multiple R d (b := 3*b) (by omega) i
      have ek : k = n*3 := Nat.eq_of_mul_eq_mul_right hb
        (he.trans (eq.trans (Nat.mul_assoc _ _ _).symm))
      simp only [mem_insert, mem_singleton] at hk
      omega
    change (u.P.extend hb).heights.card = _
    have inj : Function.Injective (fun k : ℕ => k*b) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_right hb he
    rw [grow_all u.P hb j,card_union_of_disjoint dis,card_image_of_injective _ inj,
      show u.P.heights.card = 5*d+1 from ih (by omega),
      show ({3,4,7,10,11} : Finset ℕ).card = 5 by decide]
    omega

end DSA.Hardness.Grid
