/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreePadding
public import DSA.Hardness.Occupancy
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# From matching loss to additive height loss

Each 299u units of matching deficit beyond the constant 1976 force
one unit of excess height. When the deficit is at least twice the
constant, at least half the deficit contributes to the height loss.
-/

namespace DSA.Hardness.Triples.ThreePadding
open Finset

variable {u m q K D : ℕ} {γ : ℝ} {v : Fin 3 → Fin m → Fin q}

theorem sqrt_peak (rows : m = 2*u^2) (peak : K = 32*m) :
    Real.sqrt K = 8*(u : ℝ) := by
  have he : (K : ℝ) = (8*(u : ℝ))^2 := by rw [peak,rows]; push_cast; ring
  rw [he, Real.sqrt_sq (by positivity)]

theorem gap_raw (hu : 0 < u) (loss : γ*m ≤ ((299*u*D+1976 : ℕ) : ℝ)) :
    (γ*m-1976)/(299*u) ≤ (D : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  push_cast at loss
  linarith

theorem gap (hu : 0 < u) (rows : m = 2*u^2) (peak : K = 32*m)
    (loss : γ*m ≤ ((299*u*D+1976 : ℕ) : ℝ)) (large : 2*1976 ≤ γ*m) :
    γ/2392 * Real.sqrt K ≤ (D : ℝ) := by
  rw [sqrt_peak rows peak]
  refine le_trans ?_ (gap_raw hu loss)
  rw [le_div_iff₀ (by positivity),rows]
  rw [rows] at large
  push_cast at large ⊢
  linarith

theorem matching_loss
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (recover : ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧
      q ≤ A.card + 299*u*D + 1976) :
    γ*m ≤ ((299*u*D+1976 : ℕ) : ℝ) := by
  obtain ⟨A,inj,le⟩ := recover
  exact (deficit A inj).trans (Nat.cast_le.mpr (by omega))

theorem matching_gap (hu : 0 < u) (rows : m = 2*u^2) (peak : K = 32*m)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (recover : ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧
      q ≤ A.card + 299*u*D + 1976)
    (large : 2*1976 ≤ γ*m) :
    γ/2392 * Real.sqrt K ≤ (D : ℝ) :=
  gap hu rows peak (matching_loss deficit recover) large

variable {I : Type} [Fintype I] {P : Prefix I} {H : ℝ}

theorem packing_decode (pk : P.input.peak = K)
    (read : ∀ D : ℕ, ∀ y, P.Packed y (K+D) →
      ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧ q ≤ A.card + 299*u*D + 1976)
    (hf : P.input.Feasible H) :
    K ≤ ⌊H⌋₊ ∧ ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧
      q ≤ A.card + 299*u*(⌊H⌋₊-K) + 1976 := by
  classical
  obtain ⟨y,hy⟩ := hf
  have lo := hy.peak_le
  rw [pk,Rat.cast_natCast] at lo
  have hfloor := Nat.le_floor lo
  refine ⟨hfloor,read _ (fun j => ⌊y j⌋₊) ?_⟩
  rw [Nat.add_sub_of_le hfloor]
  exact P.integral.fits (ids := univ.toList) (by simp) (P.integral.floor hy _)

omit [Fintype I] in
private theorem add_floor (hf : P.input.Feasible H) (lo : K ≤ ⌊H⌋₊)
    {c : ℝ} (le : c ≤ ((⌊H⌋₊-K : ℕ) : ℝ)) :
    K+c ≤ H := by
  obtain ⟨_,hy⟩ := hf
  rw [Nat.cast_sub lo] at le
  exact (le_sub_iff_add_le'.mp le).trans (Nat.floor_le hy.nonneg)

theorem packing_gap_raw (hu : 0 < u) (pk : P.input.peak = K)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (read : ∀ D : ℕ, ∀ y, P.Packed y (K+D) →
      ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧ q ≤ A.card + 299*u*D + 1976)
    (hf : P.input.Feasible H) :
    K+(γ*m-1976)/(299*u) ≤ H := by
  obtain ⟨lo,recov⟩ := packing_decode pk read hf
  exact add_floor hf lo (gap_raw hu (matching_loss deficit recov))

theorem packing_gap (hu : 0 < u) (rows : m = 2*u^2) (peak : K = 32*m)
    (pk : P.input.peak = K)
    (deficit : ∀ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) →
      γ*m ≤ ((q - A.card : ℕ) : ℝ))
    (read : ∀ D : ℕ, ∀ y, P.Packed y (K+D) →
      ∃ A : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑A) ∧ q ≤ A.card + 299*u*D + 1976)
    (large : 2*1976 ≤ γ*m) (hf : P.input.Feasible H) :
    K+γ/2392 * Real.sqrt K ≤ H := by
  obtain ⟨lo,recov⟩ := packing_decode pk read hf
  exact add_floor hf lo (matching_gap hu rows peak deficit recov large)

end DSA.Hardness.Triples.ThreePadding
