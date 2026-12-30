/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepPairs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rounding destination vectors by denominator halving

For integer row sums 2^k the error at each destination is at most
(2^k - 1) q numerator units, simultaneously throughout the sweep.
For arbitrary rational weights, round each row down at a sufficiently
fine dyadic denominator. Put the remainder at any positive entry of
that row. This avoids introducing a new destination, even temporarily.
-/

namespace DSA.Sweep.Pairs

open Finset

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq ι] [DecidableEq δ]
  (X : Instance ι)

private theorem one_hot (v : δ → ℤ) (hn : ∀ j, 0 ≤ v j) (hs : ∑ j, v j = 1) :
    ∃ a, ∀ j, v j = if a = j then 1 else 0 := by
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, v j ≠ 0 by omega)
  have he := sum_erase_add univ v (mem_univ a)
  have hl := sum_nonneg (s := univ.erase a) (f := v) (fun j _ => hn j)
  have hp := hn a
  have hz : ∑ j ∈ univ.erase a, v j = 0 := by omega
  refine ⟨a, fun j => ?_⟩
  by_cases hj : a = j
  · subst j
    rw [ite_eq_left rfl]
    omega
  rw [ite_eq_right hj]
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz j
    (mem_erase.mpr ⟨Ne.symm hj, mem_univ _⟩)

theorem dyadic (k : ℕ) (v : ι → δ → ℤ) (hn : ∀ i j, 0 ≤ v i j)
    (hs : ∀ i, ∑ j, v i j = 2^k) :
    ∃ f : ι → δ, (∀ i, 0 < v i (f i)) ∧ ∀ j t,
      |2^k * (∑ i ∈ X.live t, if f i = j then (1:ℤ) else 0) - amount X v j t| ≤
        (2^k-1) * (Fintype.card δ : ℤ) := by
  induction k generalizing v with
  | zero =>
    choose f hf using fun i => one_hot (v i) (hn i) (by simpa using hs i)
    refine ⟨f, fun i => by simp [hf i], fun j t => ?_⟩
    simp [amount, hf]
  | succ k ih =>
    obtain ⟨u, hu, he, hd⟩ := make_even X v hn (fun i => by rw [hs, pow_succ]; omega)
    let w := fun i j => u i j / 2
    have hw (i : ι) (j : δ) : 2 * w i j = u i j := by
      have := he i j
      unfold w
      omega
    have hw' (i : ι) (j : δ) : 0 ≤ w i j := by
      have := hu.nonneg i j
      unfold w
      omega
    have hsum (i : ι) : ∑ j, w i j = 2^k := by
      have h : 2 * ∑ j, w i j = 2^k * 2 := by
        rw [mul_sum]
        simp_rw [hw]
        rw [hu.sums, hs, pow_succ]
      omega
    obtain ⟨f, hf, hb⟩ := ih w hw' hsum
    refine ⟨f, ?_, ?_⟩
    · intro i
      have h := hf i
      have hnon := hn i (f i)
      have hdbl := hw i (f i)
      by_contra! hle
      have := hu.zero i (f i) (by omega)
      omega
    · intro j t
      have heq : amount X u j t = 2 * amount X w j t := by
        rw [amount, amount, mul_sum]
        exact sum_congr rfl fun i _ => (hw i j).symm
      have herr := abs_le.mp (hb j t)
      have hstep := abs_le.mp (hd j t)
      rw [heq] at hstep
      rw [pow_succ, abs_le]
      constructor <;> linarith

omit [DecidableEq δ] in
private theorem round_base (w : δ → ℚ) (hn : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (B : ℤ) (hb : 0 < B) :
    ∃ v : δ → ℤ, (∀ j, 0 ≤ v j) ∧ (∑ j, v j = B) ∧ (∀ j, w j = 0 → v j = 0) ∧
      ∀ j, |(v j : ℚ) - B*w j| ≤ (Fintype.card δ : ℚ) := by
  classical
  have hB : 0 ≤ (B : ℚ) := Int.cast_nonneg hb.le
  let r := fun j => ⌊(B:ℚ)*w j⌋
  have hr (j : δ) : 0 ≤ r j := Int.floor_nonneg.mpr (mul_nonneg hB (hn j))
  have hl (j : δ) : (r j : ℚ) ≤ B*w j := Int.floor_le _
  have hu (j : δ) : B*w j < (r j : ℚ)+1 := Int.lt_floor_add_one _
  let d := B - ∑ j, r j
  have hd : 0 ≤ d := by
    have h := sum_le_sum (s := univ) (fun j _ => hl j)
    rw [← mul_sum, hs, mul_one, ← Int.cast_sum] at h
    exact sub_nonneg.mpr (by exact_mod_cast h)
  have hdu : (d : ℚ) ≤ Fintype.card δ := by
    have h := sum_le_sum (s := univ) (fun j _ => (hu j).le)
    rw [← mul_sum, hs, mul_one, sum_add_distrib, ← Int.cast_sum, sum_const,
      card_univ, nsmul_eq_mul, mul_one] at h
    rw [show (d : ℚ) = (B:ℚ) - (↑(∑ j, r j) : ℚ) by exact Int.cast_sub _ _]
    linarith
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, w j ≠ 0 by linarith)
  have hcard : (1:ℚ) ≤ Fintype.card δ := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty δ from ⟨a⟩))
  refine ⟨fun j => r j + if a = j then d else 0, ?_, ?_, ?_, ?_⟩
  · intro j
    exact add_nonneg (hr j) (by split <;> omega)
  · rw [sum_add_distrib]
    simp [d]
  · intro j hj
    have he : a ≠ j := fun e => ha (e.symm ▸ hj)
    simp [r, he, hj]
  · intro j
    have hd' : 0 ≤ (d : ℚ) := Int.cast_nonneg hd
    rw [abs_le]
    dsimp only
    split <;> push_cast <;> constructor <;> linarith [hl j, hu j]

/-- Arbitrary fractions, one common height. A positive entry is selected
for every request. No assumption on common proportions is required. -/
theorem round_fractions (w : ι → δ → ℚ) (hn : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1) :
    ∃ f : ι → δ, (∀ i, 0 < w i (f i)) ∧ ∀ j t,
      |(∑ i ∈ X.live t, if f i = j then (1:ℚ) else 0) - ∑ i ∈ X.live t, w i j| ≤
        1 + (Fintype.card δ : ℚ) := by
  let k := Fintype.card ι * Fintype.card δ
  have hb : (0:ℤ) < 2^k := by positivity
  choose v hv hsum hz herr using fun i => round_base (w i) (hn i) (hs i) (2^k) hb
  obtain ⟨f, hf, he⟩ := dyadic X k v hv hsum
  refine ⟨f, fun i => ?_, fun j t => ?_⟩
  · exact lt_of_le_of_ne (hn i _) fun h => (hf i).ne' (hz _ _ h.symm)
  · let B := (2:ℚ)^k
    let N := ∑ i ∈ X.live t, if f i = j then (1:ℚ) else 0
    let M := ∑ i ∈ X.live t, w i j
    let q := (Fintype.card δ : ℚ)
    have hB : 0 < B := by unfold B; positivity
    have hq : 0 ≤ q := Nat.cast_nonneg _
    have hfirst : |B*N - (amount X v j t : ℚ)| ≤ (B-1)*q := by
      unfold B N q
      exact_mod_cast he j t
    have hsecond : |(amount X v j t : ℚ) - B*M| ≤ B := by
      unfold amount M
      rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ X.live t, q := by
          apply sum_le_sum
          intro i _
          simpa [B, q] using herr i j
        _ = ((X.live t).card : ℚ)*q := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℚ)*q :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (X.live t)) hq
        _ ≤ B := by
          unfold B q
          exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    change |N - M| ≤ 1 + q
    apply le_of_mul_le_mul_left _ hB
    rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB, mul_sub]
    rw [abs_le] at hfirst hsecond ⊢
    constructor <;> linarith

end DSA.Sweep.Pairs
