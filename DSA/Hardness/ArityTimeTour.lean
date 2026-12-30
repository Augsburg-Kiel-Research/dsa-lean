/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeSpec

@[expose] public section

/-!
# Placing the odd-arity tree in the square array

All descendants of one root and all test jobs assigned to their released
rooms stay in its interval. The root intervals are the middle halves
of the blocks in the Euler order.
-/

namespace DSA.Hardness.Arity
open Finset Spacing

variable {I : Type} (R : Type) [Fintype R] {b H m r : ℕ}

theorem place_tree (r : ℕ) (hr : 7 ≤ r ∧ r%2=1) (d : ℕ) (hb : 0 < b) (x : R → ℕ)
    (top : ∀ i, x i + 21*b*r^d ≤ H)
    (sep : ∀ i s, i ≠ s → Separate (x i) (21*b*r^d) (x s) (21*b*r^d)) :
    let u := build R r hr d b hb
    ∃ y : u.J → ℕ, u.P.Packed y H ∧ (∀ i, y (parent R r hr d hb i).val = x i) ∧
      ∀ j, ∃ i, x i ≤ y j ∧ y j + u.P.height j ≤ x i + 21*b*r^d := by
  induction d generalizing b with
  | zero =>
    simp only [pow_zero, mul_one] at top sep ⊢
    refine ⟨x, ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩,
      fun _ => rfl, fun i => ⟨i, le_rfl, le_rfl⟩⟩
    · intro i
      change (x i : ℝ) + (((21*b : ℕ) : ℚ) : ℝ) ≤ (H : ℝ)
      rw [Rat.cast_natCast]
      exact_mod_cast top i
    · intro i j hne _
      change (x i : ℝ) + (((21*b : ℕ) : ℚ) : ℝ) ≤ x j ∨
        (x j : ℝ) + (((21*b : ℕ) : ℚ) : ℝ) ≤ x i
      rw [Rat.cast_natCast]
      have h := sep i j hne
      unfold Separate at h
      exact_mod_cast h
  | succ d ih =>
    let u := build R r hr d (r*b) (Nat.mul_pos (by omega) hb)
    have hw : 21*b*r^(d+1) = 21*(r*b)*r^d := by rw [pow_succ]; ring
    rw [hw] at top sep ⊢
    obtain ⟨y,hp,hy,hc⟩ := ih (b := r*b) (Nat.mul_pos (by omega) hb) top sep
    have hu : u.P.Uniform (21*r*b) := by
      rw [Nat.mul_assoc]
      exact uniform R r hr d (b := r*b) (Nat.mul_pos (by omega) hb)
    refine ⟨home u.P r b y, extend_fits u.P hr hb hu hp, hy, ?_⟩
    intro i
    obtain ⟨s,h₁,h₂⟩ := hc (source u.P r i)
    obtain ⟨h₃,h₄⟩ := home_bounds u.P hr hb hu y i
    exact ⟨s, h₁.trans h₃, h₄.trans h₂⟩


def data {a t : ℕ} (hr : 7 ≤ r ∧ r%2=1) (hb : 0 < b) (he : 21*b*r^t = 2*a)
    (S : Prefix I) : Grid.Middle r a (middle (Grid.Block r) r hr t b hb S) where
  parent := middleParent _ r hr t hb S
  size i := (middleParent_height _ r hr t hb S i).trans he

theorem red_count (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) (hb : 0 < b) :
    (Grid.reds (build (Grid.Block r) r hr t b hb).P).card = r^2*(r^t+1) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [(specification (Grid.Block r) r hr t hb).red, Grid.block_card]
  ring

open Three.Array.Tour (index index_lt index_inj) in
theorem place {a t : ℕ} (hr : 7 ≤ r ∧ r%2=1) (hb : 0 < b) (ha : 0 < a) (he : 21*b*r^t = 2*a)
    (S : Prefix I) (hm : m = r^2*(r^t+1)) (lay : S.Layout m (21*b)) :
    ∃ z, (Grid.tape (by omega : 0 < r) ha (data hr hb he S)).Packed z (4*(2*r^2)*a) := by
  let x (i : Grid.Block r) := (4*index i+1)*a
  have high (i : Grid.Block r) : x i + 21*b*r^t ≤ 4*(2*r^2)*a := by
    rw [he, show x i = (4*index i+1)*a by rfl, ← Nat.add_mul]
    have := index_lt i
    exact Nat.mul_le_mul_right _ (by omega)
  have sep (i j : Grid.Block r) (hne : i ≠ j) :
      Separate (x i) (21*b*r^t) (x j) (21*b*r^t) := by
    unfold Separate x
    rw [he, ← Nat.add_mul, ← Nat.add_mul]
    have hn : index i ≠ index j := fun e => hne (index_inj e)
    rcases lt_or_gt_of_ne hn with h | h
    · exact .inl (Nat.mul_le_mul_right _ (by omega))
    · exact .inr (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨y,hp,hy,hc⟩ := place_tree (Grid.Block r) r hr t hb x high sep
  obtain ⟨z,hz,hz'⟩ := Grid.place_layout _ S hp (uniform _ r hr t hb)
    ((red_count hr t hb).trans hm.symm) lay
  refine Grid.place (by omega : 0 < r) ha (data hr hb he S) hz hy ?_
  rw [← he]
  rintro (j|i)
  · exact hc j
  · obtain ⟨j,h₁,h₂⟩ := hz' i
    obtain ⟨k,h₃,h₄⟩ := hc j
    exact ⟨k,h₃.trans h₁,h₂.trans h₄⟩

theorem peak [Fintype I] {a t : ℕ} (hr : 7 ≤ r ∧ r%2=1) (hb : 0 < b) (ha : 0 < a)
    (he : 21*b*r^t = 2*a) (S : Prefix I) (hm : m = r^2*(r^t+1))
    (hs : S.input.peak = ((m*(21*b) : ℕ) : ℚ)) :
    (Grid.tape (by omega : 0 < r) ha (data hr hb he S)).input.peak = ((4*(2*r^2)*a : ℕ) : ℚ) := by
  let U := build (Grid.Block r) r hr t b hb
  have s : Spec (Grid.Block r) r t b U := specification _ r hr t hb
  have total : m + U.P.blues.card = Fintype.card (Grid.Block r)*r^t := by
    have hc := Grid.color_total U.P
    rw [s.terminals] at hc
    exact (congrArg (· + U.P.blues.card) (hm.trans (red_count hr t hb).symm)).trans hc
  have cap : Fintype.card (Grid.Block r)*(21*b*r^t) = 2*(2*r^2)*a := by
    rw [Grid.block_card, he]
    ring
  apply Grid.peak
  rw [← cap]
  refine le_of_eq (U.P.splice_peak S s.full ?_)
  intro z _
  have ok := (S.input.load_le_peak z).trans_eq hs
  rw [Prefix.blueLoad_eq _ s.uniform]
  refine (add_le_add_right ok _).trans_eq ?_
  rw [← Nat.cast_add,← Nat.add_mul,Nat.add_comm U.P.blues.card,total,
    show Fintype.card (Grid.Block r)*r^t*(21*b) = Fintype.card (Grid.Block r)*(21*b*r^t) by ring]

end DSA.Hardness.Arity
