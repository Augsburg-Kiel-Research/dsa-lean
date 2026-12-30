/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridMiddleSpec
public import DSA.Hardness.ThreeArrayTour

@[expose] public section

/-!
# Placement of the grid middle

Every request in the middle stays within one of the original parent
intervals. Consequently gaps reserved for the exterior walls remain
untouched throughout both the divisions and the tests.
-/

namespace DSA.Hardness.Grid
open Finset Spacing

variable {J I : Type} (R : Type) [Fintype R] {b H m w : ℕ}

theorem place_tree (d : ℕ) (hb : 0 < b) (x : R → ℕ)
    (top : ∀ r, x r + 7*b*3^d ≤ H)
    (sep : ∀ r s, r ≠ s → Separate (x r) (7*b*3^d) (x s) (7*b*3^d)) :
    let u := build R d b hb
    ∃ y : u.J → ℕ, u.P.Packed y H ∧ (∀ r, y (parent R d hb r).val = x r) ∧
      ∀ i, ∃ r, x r ≤ y i ∧ y i + u.P.height i ≤ x r + 7*b*3^d := by
  induction d generalizing b with
  | zero =>
    simp only [pow_zero, mul_one] at top sep ⊢
    refine ⟨x, ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩,
      fun _ => rfl, fun i => ⟨i, le_rfl, le_rfl⟩⟩
    · intro i
      change (x i : ℝ) + (((7*b : ℕ) : ℚ) : ℝ) ≤ (H : ℝ)
      rw [Rat.cast_natCast]
      exact_mod_cast top i
    · intro i j hne _
      change (x i : ℝ) + (((7*b : ℕ) : ℚ) : ℝ) ≤ x j ∨
        (x j : ℝ) + (((7*b : ℕ) : ℚ) : ℝ) ≤ x i
      rw [Rat.cast_natCast]
      have h := sep i j hne
      unfold Separate at h
      exact_mod_cast h
  | succ d ih =>
    let u := build R d (3*b) (by omega)
    have hw : 7*b*3^(d+1) = 7*(3*b)*3^d := by rw [pow_succ]; ring
    rw [hw] at top sep ⊢
    obtain ⟨y,hp,hy,hc⟩ := ih (b := 3*b) (by omega) top sep
    have hu : u.P.Uniform (21*b) := by
      rw [show 21*b = 7*(3*b) by omega]
      exact (specification R d (b := 3*b) (by omega)).uniform
    refine ⟨u.P.home b y, u.P.extend_fits hb hu hp, hy, ?_⟩
    intro i
    obtain ⟨r,h₁,h₂⟩ := hc (u.P.source i)
    obtain ⟨h₃,h₄⟩ := u.P.home_bounds hb hu y i
    exact ⟨r, h₁.trans h₃, h₄.trans h₂⟩

/-- Assign the test rooms bijectively to the released red children. -/
theorem place_layout [Fintype J] (P : Prefix J) (S : Prefix I)
    {y : J → ℕ} (hp : P.Packed y H) (hu : P.Uniform w)
    (hr : (reds P).card = m) (lay : S.Layout m w) :
    ∃ z : I → ℕ, (P.splice S).Packed (Sum.elim y z) H ∧
      ∀ i, ∃ j, y j ≤ z i ∧ z i + S.height i ≤ y j + P.height j := by
  let e : Fin m ≃ ↥(reds P) := (equivFinOfCardEq hr).symm
  let src (i : I) := (e (lay.room i)).val
  let z (i : I) := y (src i).val + lay.offset i
  have inside (i : I) : y (src i).val ≤ z i ∧ z i + S.height i ≤ y (src i).val + w := by
    have := lay.inside i
    unfold z
    omega
  have away (i : I) (j : P.Last) (hne : src i ≠ j) :
      Separate (z i) (S.height i) (y j.val) w := by
    have h := hp.apart (P.parent_alive (src i)) (P.parent_alive j)
      (fun he => hne (Subtype.ext he))
    rw [hu (src i), hu j] at h
    have := inside i
    unfold Separate at *
    omega
  have fit : S.Packed z H := by
    refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
    · intro i
      rw [S.integral i, Rat.cast_natCast]
      have h := hp.top_nat (src i).val
      rw [hu (src i)] at h
      exact_mod_cast (inside i).2.trans h
    · intro i j hne hm
      rw [S.integral i, S.integral j, Rat.cast_natCast, Rat.cast_natCast]
      have h : Separate (z i) (S.height i) (z j) (S.height j) := by
        by_cases he : src i = src j
        · have hs := lay.apart i j hne hm (e.injective (Subtype.ext he))
          unfold z
          rw [he]
          unfold Separate at *
          omega
        · have hs := away i (src j) he
          have := inside j
          unfold Separate at *
          omega
      unfold Separate at h
      exact_mod_cast h
  refine ⟨z, (P.splice_packed_iff S hu).mpr ⟨hp, fit, ?_⟩, ?_⟩
  · intro i p h
    change p ∈ P.side y false at h
    obtain ⟨j,hj,rfl⟩ := P.mem_side.mp h
    apply away i j
    intro he
    have ht : P.red (src i).val = true := (mem_filter.mp (e (lay.room i)).property).2
    rw [he, hj] at ht
    contradiction
  · intro i
    refine ⟨(src i).val, (inside i).1, ?_⟩
    rw [hu (src i)]
    exact (inside i).2

theorem middle_place (d : ℕ) (hb : 0 < b) (S : Prefix I)
    (x : R → ℕ) (top : ∀ r, x r + 7*b*3^d ≤ H)
    (sep : ∀ r s, r ≠ s → Separate (x r) (7*b*3^d) (x s) (7*b*3^d))
    (lay : S.Layout (rooms R d) (7*b)) :
    ∃ y, (middle R d b hb S).Packed y H ∧ (∀ r, y (middleParent R d hb S r).val = x r) ∧
      ∀ i, ∃ r, x r ≤ y i ∧ y i + (middle R d b hb S).height i ≤ x r + 7*b*3^d := by
  obtain ⟨y,hp,hy,hc⟩ := place_tree R d hb x top sep
  have s := specification R d hb
  obtain ⟨z,hz,hz'⟩ := place_layout _ S hp s.uniform s.red lay
  refine ⟨Sum.elim y z,hz,hy,?_⟩
  rintro (j|i)
  · exact hc j
  · obtain ⟨j,h₁,h₂⟩ := hz' i
    obtain ⟨r,h₃,h₄⟩ := hc j
    exact ⟨r,h₃.trans h₁,h₂.trans h₄⟩

open Three.Array (Block) in
open Three.Array.Tour (index index_lt index_inj) in
theorem middle_tour {u a d : ℕ} (hb : 0 < b) (S : Prefix I)
    (hw : 7*b*3^d = 2*a) (lay : S.Layout (rooms (Block u) d) (7*b)) :
    ∃ y, (middle (Block u) d b hb S).Packed y (4*(2*u^2)*a) ∧
      (∀ r, y (middleParent (Block u) d hb S r).val = (4*index r+1)*a) ∧
      ∀ i, ∃ r : Block u, (4*index r+1)*a ≤ y i ∧
        y i + (middle (Block u) d b hb S).height i ≤ (4*index r+1)*a + 2*a := by
  let x (r : Block u) := (4*index r+1)*a
  have top (r : Block u) : x r + 7*b*3^d ≤ 4*(2*u^2)*a := by
    rw [hw, show x r = (4*index r+1)*a by rfl, ← Nat.add_mul]
    have := index_lt r
    exact Nat.mul_le_mul_right _ (by omega)
  have sep (r s : Block u) (hne : r ≠ s) :
      Separate (x r) (7*b*3^d) (x s) (7*b*3^d) := by
    unfold Separate x
    rw [hw, ← Nat.add_mul, ← Nat.add_mul]
    have hn : index r ≠ index s := fun e => hne (index_inj e)
    rcases lt_or_gt_of_ne hn with h | h
    · exact .inl (Nat.mul_le_mul_right _ (by omega))
    · exact .inr (Nat.mul_le_mul_right _ (by omega))
  rw [← hw]
  exact middle_place (Block u) d hb S x top sep lay

end DSA.Hardness.Grid
