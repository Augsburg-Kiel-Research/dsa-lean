/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Transfer
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting loss in the ternary construction

Here u counts unlisted requests, e counts exposed ends and D is the extra
height. Counts are natural numbers. Multiplying each bound by the size of
its unit avoids rounding errors. The hypotheses on the counts record the
geometric facts needed from the prefix and from the tests in the rooms.
-/

namespace DSA.Hardness

variable {D b z ℓ L R m K r q ν : ℕ}

/-- A failed red test can cost three parents and a failed blue test one.
Giving each exposed end weight three absorbs the cost of trimming. -/
theorem exposed_step {u e u' e' fr fb a : ℕ}
    (hu : u' ≤ 3 * (u + 2 * e + 3 * fr + fb))
    (he : e' ≤ e + 2 * fr + 2 * fb)
    (hr : fr * a ≤ 5 * D) (hb : fb * a ≤ 5 * D) :
    (u' + 3 * e') * a ≤ 3 * (u + 3 * e) * a + 120 * D := by
  have ht : u' + 3 * e' ≤ 3 * (u + 3 * e) + 15 * fr + 9 * fb := by omega
  have hm := Nat.mul_le_mul_right a ht
  rw [add_mul _ (9 * fb), add_mul _ (15 * fr), mul_assoc 15, mul_assoc 9] at hm
  omega

/-- Each contribution from an earlier round is multiplied by three at
every subsequent round. The scale of the earlier unit cancels this factor.
The initial term is retained so the estimate also applies to the array. -/
theorem ternary_levels {Φ : ℕ → ℕ} (hz : z ≤ ℓ)
    (step : ∀ i, z ≤ i → i < ℓ →
      Φ (i + 1) * (b * 3 ^ (ℓ - i - 1)) ≤ 3 * Φ i * (b * 3 ^ (ℓ - i - 1)) + 120 * D) :
    Φ ℓ * b ≤ Φ z * (b * 3 ^ (ℓ - z)) + (ℓ - z) * (120 * D) := by
  have bound (i : ℕ) (hzi : z ≤ i) (hi : i ≤ ℓ) :
      Φ i * (b * 3 ^ (ℓ - i)) ≤ Φ z * (b * 3 ^ (ℓ - z)) + (i - z) * (120 * D) := by
    induction i, hzi using Nat.le_induction with
    | base => simp
    | succ i hzi ih =>
      have h := step i hzi hi
      have hp : 3 * Φ i * (b * 3 ^ (ℓ - i - 1)) = Φ i * (b * 3 ^ (ℓ - i)) := by
        conv => rhs; rw [show ℓ - i = ℓ - i - 1 + 1 by omega, pow_succ]
        ring
      rw [hp] at h
      rw [show ℓ - (i + 1) = ℓ - i - 1 by omega, show i + 1 - z = i - z + 1 by omega,
        add_mul, one_mul, ← add_assoc]
      exact h.trans (Nat.add_le_add_right (ih (by omega)) _)
  simpa using bound ℓ hz le_rfl

/-- For the basic construction the initial list has no loss, b = 120L
and ℓ ≤ L. Including gaps with unused space costs at most D more rooms. -/
theorem prefix_loss (hz : z ≤ ℓ) (hℓ : ℓ ≤ L) (hL : 0 < L)
    {u e : ℕ → ℕ} (hstart : u z + 3 * e z = 0)
    (step : ∀ i, z ≤ i → i < ℓ → ∃ fr fb : ℕ,
      u (i + 1) ≤ 3 * (u i + 2 * e i + 3 * fr + fb) ∧
      e (i + 1) ≤ e i + 2 * fr + 2 * fb ∧
      fr * (120 * L * 3 ^ (ℓ - i - 1)) ≤ 5 * D ∧
      fb * (120 * L * 3 ^ (ℓ - i - 1)) ≤ 5 * D)
    (hR : R ≤ u ℓ + e ℓ + D) : R ≤ 2 * D := by
  have bound := ternary_levels (Φ := fun i => u i + 3 * e i) (b := 120 * L) (D := D) hz
    (fun i hzi hi => by
      obtain ⟨_, _, hu, he, hr, hb⟩ := step i hzi hi
      exact exposed_step hu he hr hb)
  simp only [hstart, zero_mul, zero_add] at bound
  have hf : u ℓ + 3 * e ℓ ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 120 * L by omega)
    exact bound.trans ((Nat.mul_le_mul_right _ ((Nat.sub_le ℓ z).trans hℓ)).trans_eq (by ring))
  omega

/-- If R rooms are missing, the outside must already hold 4R requests.
Only the residual capacity can account for underfilled rooms. -/
theorem checkpoint_loss {miss : ℕ} (hL : 0 < L)
    (hout : (4 * R + miss) * (210 * L - 1) ≤ 4 * R * (210 * L) + D) :
    miss * (209 * L) ≤ 4 * R + D := by
  rw [add_mul] at hout
  have he : 4 * R * (210 * L - 1) + 4 * R = 4 * R * (210 * L) := by
    rw [← Nat.mul_succ, show (210 * L - 1).succ = 210 * L by omega]
  have hm := Nat.mul_le_mul_left miss (show 209 * L ≤ 210 * L - 1 by omega)
  omega

/-- Count a room each time it fails. The first four load checks lose
at most 4D rooms. There are at most 64L subsequent checkpoints. -/
theorem room_loss {J : ℕ} {miss : ℕ → ℕ} (hL : 0 < L)
    (hR : R ≤ 2 * D) (hJ : J ≤ 64 * L)
    (hout : ∀ j < J, (4 * R + miss j) * (210 * L - 1) ≤ 4 * R * (210 * L) + D)
    (hread : q - ν ≤ R + 4 * D + ∑ j ∈ Finset.range J, miss j) :
    q - ν ≤ 9 * D := by
  have hb : (∑ j ∈ Finset.range J, miss j) * (209 * L) ≤ J * (4 * R + D) := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun j hj => checkpoint_loss hL
      (hout j (Finset.mem_range.mp hj)))).trans_eq (by simp)
  have ht : (∑ j ∈ Finset.range J, miss j) ≤ 3 * D := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 209 * L by omega)
    exact hb.trans ((Nat.mul_le_mul hJ (show 4 * R + D ≤ 9 * D by omega)).trans (by
      ring_nf
      omega))
  omega

/-- The prefix only has to work when D < K/(7r). Beyond that threshold
the desired loss bound follows directly from the peak. -/
theorem matching_loss (hL : 0 < L) (hr : r ≤ 3 * L) (hpeak : 840 * L * m ≤ K)
    (hq : q ≤ m) (small : 7 * r * D < K → q - ν ≤ 9 * D) :
    q - ν ≤ 9 * D := by
  by_cases h : 7 * r * D < K
  · exact small h
  have hhi : 7 * r * D ≤ 840 * L * D := Nat.mul_le_mul_right _ (by omega)
  have hm : m ≤ D := Nat.le_of_mul_le_mul_left
    (hpeak.trans ((Nat.le_of_not_gt h).trans hhi)) (by omega)
  omega

/-- For K = (2m − 1)·840L and L = ⌈log₂ m⌉ the reduction has these
peak bounds. In particular L ≤ log₂ K, including the rounding of L. -/
theorem peak_bounds (hm : 2 ≤ m) (hL : L = Nat.clog 2 m)
    (hK : K = (2 * m - 1) * (840 * L)) :
    0 < L ∧ 2 ≤ K ∧ 840 * L * m ≤ K ∧ K ≤ 1680 * m * L ∧
    (L : ℝ) ≤ Real.log K / Real.log 2 := by
  have hp : 0 < L := hL.symm ▸ Nat.clog_pos (by decide : 1 < 2) hm
  have hlo : 840 * L * m ≤ K := by
    rw [hK, Nat.mul_comm (2 * m - 1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hhi : K ≤ 1680 * m * L := by
    rw [hK]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le (2 * m) 1)).trans_eq (by ring)
  have ht := (Nat.mul_le_mul_right m (show 2 ≤ 840 * L by omega)).trans hlo
  have hk : 2 ≤ K := by omega
  refine ⟨hp, hk, hlo, hhi, ?_⟩
  have hb : 2 ^ L ≤ K := by
    rw [hL]
    have hs : 2 ^ Nat.clog 2 m < 2 * m := by simpa using (exponent_bounds hm (by decide : 0 < 1)).2.2.2
    exact hs.le.trans ht
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (by norm_num) _) (by exact_mod_cast hb)

/-- A loss of γm triples in a No instance forces the claimed logarithmic
gap. The small-extra-height premise is supplied by the list and room counts. -/
theorem logarithmic_gap {γ : ℝ} (hγ : 0 ≤ γ) (hm : 2 ≤ m)
    (hL : L = Nat.clog 2 m) (hK : K = (2 * m - 1) * (840 * L))
    (hr : r ≤ 3 * L) (hq : q ≤ m) (hno : γ * m ≤ ((q - ν : ℕ) : ℝ))
    (small : 7 * r * D < K → q - ν ≤ 9 * D) :
    (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ ((K + D : ℕ) : ℝ) := by
  obtain ⟨hp, _, hlo, hhi, hlog⟩ := peak_bounds hm hL hK
  have hpos : (0 : ℝ) < Real.log K / Real.log 2 := (Nat.cast_pos.mpr hp).trans_le hlog
  have hmatch : γ * m ≤ 9 * (D : ℝ) :=
    hno.trans (by exact_mod_cast matching_loss hp hr hlo hq small)
  rw [Nat.cast_add, add_mul, one_mul, add_le_add_iff_left, div_mul_eq_mul_div,
    div_le_iff₀ hpos, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 15120)]
  calc
    γ * K ≤ γ * (1680 * (m : ℝ) * L) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hγ
    _ = 1680 * (γ * m) * L := by ring
    _ ≤ 1680 * (9 * D) * (Real.log K / Real.log 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmatch (by norm_num)) hlog
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- The selected starting level is admissible and its width is at most 3L. -/
theorem level_bounds (hm : 2 ≤ m) (hternary : 2 * m - 1 = 3 ^ ℓ)
    (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L)) :
    z ≤ ℓ ∧ ℓ ≤ L ∧ 3 ^ z ≤ 3 * L := by
  have hp : 0 < L := hL.symm ▸ Nat.clog_pos (by decide : 1 < 2) hm
  have h2 (i : ℕ) : 2 * 2 ^ i ≤ 3 ^ i + 1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have : 0 < 3 ^ i := Nat.pow_pos (by decide)
      rw [pow_succ, pow_succ]
      omega
  have hℓ : 0 < ℓ := by
    by_contra! h
    rw [show ℓ = 0 by omega, pow_zero] at hternary
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]
    have hLm : L ≤ m := hL.trans_le (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
    exact max_le hℓ (Nat.clog_le_of_le_pow (hLm.trans (by omega)))
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [hL]
    have := h2 ℓ
    exact (show 2 ^ ℓ ≤ m by omega).trans (Nat.le_pow_clog (by decide) m)
  · rw [hz]
    by_cases h : 1 < L
    · have hpos := Nat.clog_pos (by decide : 1 < 3) h
      rw [max_eq_right hpos, ← Nat.succ_pred_eq_of_pos hpos, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 3 h).le
    · rw [Nat.clog_of_right_le_one (by omega), max_eq_left (by decide), pow_one]
      omega

/-- Compose the counting estimates for the actual number of checkpoints.
The small-extra-height case records the local counts needed from a packing,
including a matching extracted from its G regular rooms. -/
theorem gap_of_counts {γ : ℝ} (hγ : 0 ≤ γ) (hm : 2 ≤ m)
    (hternary : 2 * m - 1 = 3 ^ ℓ) (hL : L = Nat.clog 2 m)
    (hz : z = max 1 (Nat.clog 3 L)) (hK : K = (2 * m - 1) * (840 * L))
    (hq : q ≤ m) (hno : γ * m ≤ ((q - ν : ℕ) : ℝ))
    (counts : 7 * 3 ^ z * D < K →
      ∃ (u e : ℕ → ℕ) (R G : ℕ) (initial miss : ℕ → ℕ),
      u z + 3 * e z = 0 ∧
      (∀ i, z ≤ i → i < ℓ → ∃ fr fb : ℕ,
        u (i + 1) ≤ 3 * (u i + 2 * e i + 3 * fr + fb) ∧
        e (i + 1) ≤ e i + 2 * fr + 2 * fb ∧
        fr * (120 * L * 3 ^ (ℓ - i - 1)) ≤ 5 * D ∧
        fb * (120 * L * 3 ^ (ℓ - i - 1)) ≤ 5 * D) ∧
      R ≤ u ℓ + e ℓ + D ∧
      (∀ j < 4, initial j ≤ D) ∧
      (∀ j < 56 * L + 8, (4 * R + miss j) * (210 * L - 1) ≤ 4 * R * (210 * L) + D) ∧
      m - G ≤ R + (∑ j ∈ Finset.range 4, initial j) + ∑ j ∈ Finset.range (56 * L + 8), miss j ∧
      q - ν ≤ m - G) :
    (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ ((K + D : ℕ) : ℝ) := by
  obtain ⟨hzℓ, hℓL, hr⟩ := level_bounds hm hternary hL hz
  have hp := (peak_bounds hm hL hK).1
  apply logarithmic_gap hγ hm hL hK hr hq hno
  intro hsmall
  obtain ⟨_, _, R, _, initial, miss, h0, step, hR, hi, hout, hbad, hread⟩ := counts hsmall
  have hrooms := prefix_loss hzℓ hℓL hp h0 step hR
  have hinit : (∑ j ∈ Finset.range 4, initial j) ≤ 4 * D :=
    (Finset.sum_le_sum (fun j hj => hi j (Finset.mem_range.mp hj))).trans_eq (by simp)
  exact room_loss hp hrooms (by omega) hout
    (hread.trans (hbad.trans (Nat.add_le_add_right (Nat.add_le_add_left hinit R) _)))

end DSA.Hardness
