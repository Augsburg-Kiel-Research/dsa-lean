/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridScaleLoss
public import DSA.Hardness.Occupancy

@[expose] public section

/-!
## Logarithmic excess at the two grid scales

Rounding takes place only after a feasible real packing is given.
The matching loss has a part proportional to the excess and a
constant part per terminal of one parent. A large enough array
absorbs the latter at both scales.
-/

namespace DSA.Hardness.Grid.Scale
open Finset
variable {m q d L K : ℕ} (s : Scale m d L) {γ H : ℝ} {v : Fin 3 → Fin m → Fin q}
    {I : Type} [Fintype I] {P : Prefix I}
include s

omit [Fintype I] in
private theorem absorb {T E : ℕ} (large : 150 ≤ γ*(d : ℝ)^2) (he : E ≤ 75)
    (loss : γ*m ≤ ((T+E*(3^d+1) : ℕ) : ℝ)) : γ*m ≤ 2*(T : ℝ) := by
  have hh : 2*(E : ℝ) ≤ γ*(d : ℝ)^2 := (show 2*(E : ℝ) ≤ 150 by
    have le : (E : ℝ) ≤ 75 := by exact_mod_cast he
    linarith).trans large
  have le : 2*(E : ℝ)*((3 : ℝ)^d+1) ≤ γ*m := by
    rw [s.rows_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  push_cast at loss
  linarith

private theorem pass (large : 150 ≤ γ*(d : ℝ)^2)
    (peak : P.input.peak = K) (lo : 2*m ≤ K)
    (deficit : ∀ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) →
      γ*m ≤ ((q - B.card : ℕ) : ℝ))
    (T : ℕ → ℕ) {E : ℕ} (he : E ≤ 75)
    (read : ∀ D : ℕ, ∀ y, P.Packed y (K+D) →
      ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧
        q ≤ B.card + T D + E*(3^d+1))
    {c : ℝ} (hc : 0 < c)
    (estimate : ∀ D : ℕ, γ*m ≤ 2*(T D : ℝ) → γ*K ≤ c*D*L)
    (hf : P.input.Feasible H) :
    (1 + (γ / c) / (Real.log K / Real.log 2)) * K ≤ H := by
  classical
  obtain ⟨y,hy⟩ := hf
  have hp := hy.peak_le
  rw [peak,Rat.cast_natCast] at hp
  have floor := Nat.le_floor hp
  let D := ⌊H⌋₊ - K
  have eq : K+D = ⌊H⌋₊ := Nat.add_sub_of_le floor
  have packed : P.Packed (fun i => ⌊y i⌋₊) (K+D) := by
    rw [eq]
    exact P.integral.fits (ids := univ.toList) (by simp) (P.integral.floor hy _)
  obtain ⟨B,hi,loss⟩ := read D _ packed
  have bound := estimate D (s.absorb large he
    ((deficit B hi).trans (Nat.cast_le.mpr (by omega))))
  have log := s.log_lower lo
  have pos : 0 < Real.log K / Real.log 2 := (Nat.cast_pos.mpr s.bits_pos).trans_le log
  refine le_trans ?_ (show ((K+D : ℕ) : ℝ) ≤ H by rw [eq]; exact Nat.floor_le hy.nonneg)
  rw [Nat.cast_add,add_mul,one_mul,add_le_add_iff_left,div_mul_eq_mul_div,
    div_le_iff₀ pos,div_mul_eq_mul_div,div_le_iff₀ hc]
  exact bound.trans ((mul_le_mul_of_nonneg_left log (by positivity : 0 ≤ c*D)).trans_eq (by ring))

theorem small_gap (hγ : 0 ≤ γ) (large : 150 ≤ γ*(d : ℝ)^2)
    (peak : P.input.peak = ((4*(2*d^2)*(42*3^d) : ℕ) : ℚ))
    (deficit : ∀ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) →
      γ*m ≤ ((q - B.card : ℕ) : ℝ))
    (read : ∀ D : ℕ, ∀ y, P.Packed y (4*(2*d^2)*(42*3^d)+D) →
      ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧
        q ≤ B.card + 16*L*D + 25*(3^d+1))
    (hf : P.input.Feasible H) :
    let K : ℕ := 4*(2*d^2)*(42*3^d)
    (1 + (γ / 10752) / (Real.log K / Real.log 2)) * K ≤ H := by
  obtain ⟨hl,hu⟩ := s.small_peak
  refine s.pass large peak (by omega) deficit (fun D => 16*L*D)
    (by decide : 25 ≤ 75) read (by norm_num : (0 : ℝ) < 10752) ?_ hf
  intro D h
  push_cast at h
  calc
    _ ≤ γ*(336*(m : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hγ
    _ = 336*(γ*m) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 336)).trans_eq (by ring)

theorem large_gap (hγ : 0 ≤ γ) (large : 150 ≤ γ*(d : ℝ)^2)
    (peak : P.input.peak = ((4*(2*d^2)*(420*L*3^d) : ℕ) : ℚ))
    (deficit : ∀ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) →
      γ*m ≤ ((q - B.card : ℕ) : ℝ))
    (read : ∀ D : ℕ, ∀ y, P.Packed y (4*(2*d^2)*(420*L*3^d)+D) →
      ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧
        q ≤ B.card + 11*D + 75*(3^d+1))
    (hf : P.input.Feasible H) :
    let K : ℕ := 4*(2*d^2)*(420*L*3^d)
    (1 + (γ / 73920) / (Real.log K / Real.log 2)) * K ≤ H := by
  obtain ⟨hl,hu⟩ := s.large_peak
  have lo : 2*m ≤ 4*(2*d^2)*(420*L*3^d) :=
    (le_trans (by omega : 2*m ≤ 1680*m) (Nat.le_mul_of_pos_right _ s.bits_pos)).trans hl
  refine s.pass large peak lo deficit (fun D => 11*D)
    (le_refl 75) read (by norm_num : (0 : ℝ) < 73920) ?_ hf
  intro D h
  push_cast at h
  calc
    _ ≤ γ*(3360*(m : ℝ)*L) := mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hγ
    _ = (3360*(L : ℝ))*(γ*m) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3360*(L : ℝ))).trans_eq (by ring)

end DSA.Hardness.Grid.Scale
