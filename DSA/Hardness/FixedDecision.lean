/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Threshold
public import DSA.Hardness.SixGap
public import DSA.Hardness.ThreeGap

@[expose] public section

/-!
# Rational placements on the fixed-height arrays
-/

namespace DSA.Hardness.Triples.ThreePadding

variable {M V C b : ℕ} {Y : Prop} {F : Formula M V} {β : ℝ}

theorem six_sep {u L K : ℕ} {γ : ℝ} (hu : 0 < u) (hl : 0 < L)
    (hk : 0 < K) (hc : 0 < C) (large : 540*48 < C*γ) :
    (1+1/((C*u*L : ℕ) : ℝ))*K < (1+γ/(540*48*u*L))*K := by
  apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr hk)
  apply add_lt_add_right
  push_cast
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,← mul_assoc γ,← mul_assoc γ,mul_comm γ]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right large
    (Nat.cast_pos.mpr hu)) (Nat.cast_pos.mpr hl)

theorem six_decision (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 540*48 < C*fraction β 32 b) :
    let n := sixRepeat β b
    let P := sixOutput (F.replicate n) (Nat.mul_pos (sixRepeat_pos β b) hM)
    let d := C*side (n*M)*bits (n*M)
    0 < d ∧ Decodes P (sixPeak (n*M)) d Y := by
  intro n P d
  have pos := Nat.mul_pos (sixRepeat_pos β b) hM
  have hu := six_side_pos pos
  have hl := (six_bits pos).1
  have hk : 0 < sixPeak (n*M) := lt_of_lt_of_le (Nat.mul_pos (by decide) pos)
    (six_peak_bounds pos).1
  have hd := Nat.mul_pos (Nat.mul_pos hc hu) hl
  obtain ⟨_,_,yes',no'⟩ := six_result hM hb hβ
  exact ⟨hd,decodes P hd (six_sep hu hl hk hc large) (fun h => yes' (hy h))
    (fun h => no' (hn h))⟩

set_option maxHeartbeats 600000 in
theorem three_decision (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 299*64 < C*fraction β 32 b) :
    let n := repeats β b
    let P := output (F.replicate n) (Nat.mul_pos (repeats_pos hβ b) hM)
    let d := C*side (n*M)
    0 < d ∧ Decodes P (peak (n*M)) d Y := by
  intro n P d
  have hu := side_pos (Nat.mul_pos (repeats_pos hβ b) hM)
  have hd := Nat.mul_pos hc hu
  have res := three_heights hM hb hβ
  exact ⟨hd,decodes (K := peak (n*M)) (Y := Y) (G := (peak (n*M) : ℝ) +
    fraction β 32 b/2392 * Real.sqrt (peak (n*M))) P hd (separation hu (peak_eq (n*M)) hc large)
    (fun h => res.2.2.2.1 (hy h)) (fun h => res.2.2.2.2 (hn h))⟩

end DSA.Hardness.Triples.ThreePadding
