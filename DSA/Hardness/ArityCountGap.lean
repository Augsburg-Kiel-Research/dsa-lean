/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountLoss
public import DSA.Hardness.ArityTimeFormula
public import DSA.Hardness.GridCapacityRead
public import DSA.Hardness.Occupancy

@[expose] public section

/-!
# Excess height in the fixed-round grids

The arithmetic uses the occupancy of the surviving rooms, the
loss bound over the rounds, and the bound on the number of array
exceptions. The final rounding step allows real-valued placements.
-/

namespace DSA.Hardness.Arity

theorem denominator_pos (t : ℕ) : 0 < denominator t := by unfold denominator; omega

namespace Scale
open Finset

variable {m q r t L k D : ℕ} (s : Scale m r t L) {γ H : ℝ} {v W : Fin 3 → Fin m → Fin q}

def Recovery (v W : Fin 3 → Fin m → Fin q) : Prop :=
  ∀ D y, (s.output v W).Packed y (4*(2*r^2)*(420*L*r^t)+D) →
    ∃ z A X Y, Grid.Capacity (s.tests v W) z A m D (21*(40*L)) ∧
      m ≤ A.card + D + Y ∧ X ≤ (48*r+5)*(D/(420*L*r^t))+50 ∧ Cost r t (40*L) D X Y

include s

theorem excess (hγ : 0 ≤ γ) (large : 300*240^t ≤ γ*(r : ℝ)^2)
    (deficit : γ*m ≤ ((q-k : ℕ) : ℝ))
    (loss : (q-k)*(840*L) ≤ (8*(840*L)+3*coefficient t*r)*D + 150*240^t*r^t*(840*L)) :
    γ*((4*(2*r^2)*(420*L*r^t) : ℕ) : ℝ) ≤ denominator t * (D : ℝ) * r := by
  have absorb : 300*240^t*(r : ℝ)^t ≤ γ*m := by
    refine (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ (r : ℝ)^t)).trans ?_
    rw [mul_assoc, ← pow_add, add_comm 2 t]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.power.1) hγ
  have realLoss := (Nat.cast_le (α := ℝ)).mpr loss
  push_cast at realLoss
  have est : γ*m*(840*L) ≤ 2*((8*(840*(L : ℝ))+3*coefficient t*r)*D) := by
    have low := mul_le_mul_of_nonneg_right deficit (by positivity : 0 ≤ 840*(L : ℝ))
    have high := mul_le_mul_of_nonneg_right absorb (by positivity : 0 ≤ 840*(L : ℝ))
    linarith only [low,high,realLoss]
  have bound : 64*(840*L) + 24*coefficient t*r ≤ denominator t*r := by
    unfold denominator
    rw [Nat.add_mul, Nat.mul_assoc (64*840), ← Nat.mul_assoc 64 840]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ s.bits_le) _
  calc
    _ ≤ γ*((3360*m*L : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.peak_bounds.2) hγ
    _ = 4*(γ*m*(840*L)) := by push_cast; ring
    _ ≤ 4*(2*((8*(840*(L : ℝ))+3*coefficient t*r)*D)) :=
      mul_le_mul_of_nonneg_left est (by norm_num)
    _ = ((64*(840*L) + 24*coefficient t*r : ℕ) : ℝ)*D := by push_cast; ring
    _ ≤ ((denominator t*r : ℕ) : ℝ)*D :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)
    _ = _ := by push_cast; ring

theorem read (recovery : s.Recovery v W) (hq : q ≤ m) (hw : Lists v W)
    (y : s.Job v W → ℕ) (packed : (s.output v W).Packed y (4*(2*r^2)*(420*L*r^t)+D)) :
    ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧
      (q-B.card)*(840*L) ≤ (8*(840*L)+3*coefficient t*r)*D + 150*240^t*r^t*(840*L) := by
  obtain ⟨z,A,X,Y,h,rooms,start,cost⟩ := recovery D y packed
  rw [show 21*(40*L) = 4*(210*L) by omega] at h
  obtain ⟨B,hi,size⟩ := Grid.Capacity.program_matching (hm := s.rows_pos) (hu := s.unit_ge)
    (y := z) h hq s.width hw s.bits_pos
  exact ⟨B,hi,s.matching_loss start cost (by omega) size⟩

theorem gap (recovery : s.Recovery v W) (hq : q ≤ m) (hw : Lists v W)
    (hγ : 0 ≤ γ) (large : 300*240^t ≤ γ*(r : ℝ)^2)
    (deficit : ∀ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) →
      γ*m ≤ ((q - B.card : ℕ) : ℝ))
    (hf : (s.output v W).input.Feasible H) :
    let K : ℕ := 4*(2*r^2)*(420*L*r^t)
    (1 + (γ / denominator t) / r) * K ≤ H := by
  classical
  intro K
  obtain ⟨y,hy⟩ := hf
  have hp := hy.peak_le
  rw [s.output_peak hw,Rat.cast_natCast] at hp
  let D := ⌊H⌋₊ - K
  have eq : K+D = ⌊H⌋₊ := Nat.add_sub_of_le (Nat.le_floor hp)
  let P := s.output v W
  have packed : P.Packed (fun i => ⌊y i⌋₊) (K+D) := by
    rw [eq]
    exact P.integral.fits (ids := univ.toList) (by simp) (P.integral.floor hy _)
  obtain ⟨B,hi,loss⟩ := s.read recovery hq hw _ packed
  have bound := s.excess hγ large (deficit B hi) loss
  refine le_trans ?_ (show ((K+D : ℕ) : ℝ) ≤ H by rw [eq]; exact Nat.floor_le hy.nonneg)
  rw [Nat.cast_add,add_mul,one_mul,add_le_add_iff_left,div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr s.pos), div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr (denominator_pos t))]
  exact bound.trans_eq (by ring)

end Scale
end DSA.Hardness.Arity
