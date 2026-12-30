/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoBisectData
public import DSA.Hardness.FillerPlace

@[expose] public section

/-!
## Bisection at a height threshold

A short request yields two labels and a tall request one. The integer
calendar measures every height in half-unit cells. Dividing by two
then gives the rational heights of the actual bisection.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J : Type} (P : Prefix J) (c : ℕ)

def halfCount (j : J) : ℕ := if P.height j ≤ c then 2 else 1

abbrev Halves := Σ j : J, Fin (P.halfCount c j)

def halfUnits : Prefix (P.Halves c) where
  T := P.T
  start i := P.start i.1
  stop i := P.stop i.1
  height i := if P.height i.1 ≤ c then P.height i.1 else 2*P.height i.1
  red i := P.red i.1
  valid i := P.valid i.1
  pos i := by
    have := P.pos i.1
    split <;> omega
  endBy i := P.endBy i.1

def halve : Instance (P.Halves c) where
  start := (P.halfUnits c).input.start
  stop := (P.halfUnits c).input.stop
  height i := ((P.halfUnits c).height i : ℚ)/2
  valid := (P.halfUnits c).input.valid
  pos i := div_pos ((P.halfUnits c).input.pos i) (by decide)

theorem halve_height (i : P.Halves c) :
    (P.halve c).height i =
    if P.height i.1 ≤ c then (P.height i.1 : ℚ)/2 else (P.height i.1 : ℚ) := by
  simp only [halve, halfUnits]
  split <;> push_cast <;> ring

variable [Fintype J]

theorem half_card : Fintype.card (P.Halves c) ≤ 2*Fintype.card J := by
  have bound (j : J) : P.halfCount c j ≤ 2 := by unfold halfCount; split <;> decide
  rw [Fintype.card_sigma]
  simpa [Nat.mul_comm] using sum_le_sum (s:=univ) (fun j _ => bound j)

theorem half_load (t : ℚ) : (P.halve c).load t = P.input.load t := by
  simp only [Instance.load, Instance.live, sum_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  simp only [halve_height]
  change (∑ _ : Fin (P.halfCount c j), if P.input.Active j t then
    (if P.height j ≤ c then (P.height j : ℚ)/2 else (P.height j : ℚ)) else 0) =
    if P.input.Active j t then (P.height j : ℚ) else 0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold halfCount
  split_ifs <;> push_cast <;> ring

theorem half_peak : (P.halve c).peak = P.input.peak := by
  apply le_antisymm
  · apply Instance.peak_le
    intro t
    rw [P.half_load]
    exact P.input.load_le_peak t
  · apply Instance.peak_le
    intro t
    rw [← P.half_load c]
    exact (P.halve c).load_le_peak t

theorem halfUnits_load (t : ℚ) : (P.halfUnits c).input.load t = 2*P.input.load t := by
  rw [← half_load P c t, Instance.load, Instance.load, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [(P.halfUnits c).integral]
  change ((P.halfUnits c).height i : ℚ) = 2*(((P.halfUnits c).height i : ℚ)/2)
  ring

theorem halfUnits_extra (K t : ℕ) :
    (P.halfUnits c).extraCount (2*K) t = 2*P.extraCount K t := by
  have h := P.halfUnits_load c t
  rw [load_nat, load_nat, ← Nat.cast_ofNat (n:=2), ← Nat.cast_mul, Nat.cast_inj] at h
  rw [extraCount, extraCount, h, Nat.mul_sub]

/-- Every address in the bisection certificate lies on the half-integral grid. -/
theorem half_optimal {K : ℕ} (hk : P.input.peak = K) {y : P.Halves c → ℕ}
    (hp : (P.halfUnits c).Packed y (2*K)) :
    (P.halve c).Optimal (fun i => (y i : ℝ)/2) K := by
  let T := P.halfUnits c
  refine ⟨⟨Nat.cast_nonneg _, fun i => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_, ?_⟩, ?_⟩
  · intro i
    have h : (y i : ℝ) + (T.height i : ℝ) ≤ ((2*K : ℕ) : ℝ) := by
      exact_mod_cast hp.top_nat i
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    change (y i : ℝ)/2 + ((((T.height i : ℕ) : ℚ)/2 : ℚ) : ℝ) ≤ K
    push_cast
    linarith
  · intro i j ne meet
    have sep := hp.sep i j ne meet
    rw [T.integral i, T.integral j, Rat.cast_natCast, Rat.cast_natCast] at sep
    simp only [halve, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    rcases sep with h | h
    · left; linarith
    · right; linarith
  · rintro H ⟨z,hz⟩
    have h := hz.peak_le
    rwa [P.half_peak c, hk, Rat.cast_natCast] at h

end DSA.Hardness.Prefix
