/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.SixArithmetic
public import DSA.Hardness.SixRead

@[expose] public section

/-!
# The gap at the six prescribed heights
-/

namespace DSA.Hardness.Triples.ThreePadding
open Finset

variable {M V b : ℕ} {β H : ℝ} {F : Formula M V}

theorem six_recover (F : Formula M V) (hM : 0 < M) :
    ∀ D y, (sixOutput F hM).Packed y (sixPeak M+D) →
      ∃ A : Finset (Fin (rows M)), (∀ g, Set.InjOn (values (extra M) F g) ↑A) ∧
        6*M+extra M ≤ A.card + 270*bits M*side M*D + 2650*bits M :=
  Grid.six_read (hu := six_side_pos hM) (hm := rows_pos hM)
    (side_ge hM) (rows_eq M) (size M) (Nat.le_pow_clog (by decide : 1 < 2) (rows M))
    (lists F) (six_bits hM).1

private theorem floor_height {I : Type} [Fintype I] (P : Prefix I) (K : ℕ)
    (peak : P.input.peak = K) (hf : P.input.Feasible H) :
    ∃ (D : ℕ) (y : I → ℕ), P.Packed y (K+D) ∧ ((K+D : ℕ) : ℝ) ≤ H := by
  obtain ⟨y,hy⟩ := hf
  have hp := hy.peak_le
  rw [peak,Rat.cast_natCast] at hp
  refine ⟨⌊H⌋₊ - K, fun i => ⌊y i⌋₊,?_⟩
  rw [Nat.add_sub_of_le (Nat.le_floor hp)]
  exact ⟨P.integral.fits (ids := univ.toList) (by simp) (P.integral.floor hy _),
    Nat.floor_le hy.nonneg⟩

theorem six_no (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (large : 5300 ≤ fraction β 32 b * side M)
    (hf : (sixOutput F hM).input.Feasible H) :
    (1+fraction β 32 b/(540*48*side M*bits M))*sixPeak M ≤ H := by
  obtain ⟨D,y,fit,le⟩ := floor_height (sixOutput F hM) (sixPeak M) (six_peak F hM) hf
  obtain ⟨A,inj,size⟩ := six_recover F hM D y fit
  refine le_trans (six_excess (D := D) (six_side_pos hM) (six_bits hM).1
    (six_bits hM).2 (rows_eq M) large ?_) le
  exact (deficit hM hb hβ bad A inj).trans (Nat.cast_le.mpr (by omega))

theorem six_result (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β) :
    let n := sixRepeat β b
    let P := sixOutput (F.replicate n) (Nat.mul_pos (sixRepeat_pos β b) hM)
    let K := sixPeak (n*M)
    P.heights = {5,6,7,12,24,48} ∧ P.input.peak = K ∧
      ((∃ a, F.Satisfies a) → ∃ y, P.Packed y K) ∧
      ((∀ a, β*M ≤ (F.violated a).card) → ∀ H, P.input.Feasible H →
        (1+fraction β 32 b/(540*48*side (n*M)*bits (n*M)))*K ≤ H) :=
  ⟨six_heights (F.replicate _) (Nat.mul_pos (sixRepeat_pos β b) hM),
    six_peak (F.replicate _) (Nat.mul_pos (sixRepeat_pos β b) hM),
    fun h => h.elim fun _ ha =>
      six_yes (F := F.replicate (sixRepeat β b)) (Nat.mul_pos (sixRepeat_pos β b) hM)
        (Formula.replicate_yes ha _),
    fun bad _ hf => six_no (F := F.replicate (sixRepeat β b)) (Nat.mul_pos (sixRepeat_pos β b) hM)
      (Formula.replicate_bounded hb _) hβ (Formula.replicate_bad bad _)
      (sixRepeat_large hM hβ b) hf⟩

end DSA.Hardness.Triples.ThreePadding
