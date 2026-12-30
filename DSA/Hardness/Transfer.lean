/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Deciding a logarithmic gap with one approximation call

Let S denote the size of the original input and K the peak of its DSA image.
Any polynomial bound K ≤ S^A suffices for this step. Using the original size
to choose the accuracy keeps the exponential parameter between S and 2S.
The two implications supplied to the decision theorem are the completeness
and soundness obligations for the reduction.
-/

namespace DSA.Hardness

variable {S K A C : ℕ} {c : ℝ}

/-- The chosen denominator is a multiple of C, so the division in the exponent is exact. -/
theorem exponent_bounds (hS : 2 ≤ S) (hC : 0 < C) :
    let d := C * Nat.clog 2 S
    0 < d ∧ d / C = Nat.clog 2 S ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S := by
  have ht := Nat.clog_pos (by decide : 1 < 2) hS
  have he := Nat.mul_div_cancel_left (Nat.clog 2 S) hC
  refine ⟨Nat.mul_pos hC ht, he, he.symm ▸ ?_, ?_⟩
  · exact Nat.le_pow_clog (by decide) S
  · rw [he, ← Nat.succ_pred_eq_of_pos ht, pow_succ, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self 2 hS) (by decide)

/-- Bounding the peak by a power of two and separating the two guarantees strictly. -/
theorem separation (hS : 2 ≤ S) (hK : 2 ≤ K) (hsize : K ≤ S ^ A)
    (hC : A < C) (hgap : (A : ℝ) < C * c) :
    let d := C * Nat.clog 2 S
    K ≤ 2 ^ d ∧ 1 / (d : ℝ) < c / (Real.log K / Real.log 2) := by
  have ht := Nat.clog_pos (by decide : 1 < 2) hS
  have hb : K ≤ 2 ^ (A * Nat.clog 2 S) := by
    rw [Nat.mul_comm, pow_mul]
    exact hsize.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) S) A)
  refine ⟨hb.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hC.le)), ?_⟩
  have hK' : (1 : ℝ) < K := by exact_mod_cast (show 1 < K from hK)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : 0 < C * Nat.clog 2 S := Nat.mul_pos (Nat.zero_lt_of_lt hC) ht
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hd) (div_pos (Real.log_pos hK') hl)).mpr
  rw [one_mul]
  have hlog : Real.log K / Real.log 2 ≤ ((A * Nat.clog 2 S : ℕ) : ℝ) := by
    apply (div_le_iff₀ hl).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans hK') (by exact_mod_cast hb)
  refine hlog.trans_lt ?_
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc c, mul_comm c]
  exact mul_lt_mul_of_pos_right hgap (Nat.cast_pos.mpr ht)

variable {ι : Type} [Fintype ι] {X : Instance ι} {yes : Prop}

/-- At the chosen accuracy, comparing the returned height with the threshold
decides the input. The comparison uses only the peak and the denominator. -/
theorem transfer (hS : 2 ≤ S) (hK : 2 ≤ K) (hsize : K ≤ S ^ A)
    (hC : A < C) (hgap : (A : ℝ) < C * c) (hpeak : X.peak = K)
    (hyes : yes → X.Feasible K)
    (hno : ¬yes → ∀ T, X.Feasible T → (1 + c / (Real.log K / Real.log 2)) * K ≤ T) :
    let d := C * Nat.clog 2 S
    0 < d ∧ K ≤ 2 ^ d ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S ∧
    1 / (d : ℝ) < c / (Real.log K / Real.log 2) ∧
    ∀ y H, X.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * X.peak ↔ yes) := by
  obtain ⟨hd, _, hlo, hhi⟩ := exponent_bounds hS (Nat.zero_lt_of_lt hC)
  obtain ⟨hpow, hsep⟩ := separation hS hK hsize hC hgap
  refine ⟨hd, hpow, hlo, hhi, hsep, ?_⟩
  intro y H hout
  rw [hpeak, Rat.cast_natCast]
  refine ⟨fun h => ?_, fun hy => hout.2 _ (hyes hy)⟩
  by_contra hn
  have hlt := mul_lt_mul_of_pos_right (add_lt_add_right hsep 1)
    (Nat.cast_pos.mpr (show 0 < K by omega) : (0 : ℝ) < K)
  exact (not_lt_of_ge (hno hn H ⟨y, hout.1⟩)) (h.trans_lt hlt)

/-- For integral data, one can test the actual returned placement using only
integer arithmetic. The bound H in the approximation guarantee may be slack.
The fractions need only have positive denominators. -/
theorem integer_decision {d : ℕ} (hd : 0 < d) (hK : 2 ≤ K)
    (hsep : 1 / (d : ℝ) < c / (Real.log K / Real.log 2))
    (hpeak : X.peak = K) (hyes : yes → X.Feasible K)
    (hno : ¬yes → ∀ T, X.Feasible T → (1 + c / (Real.log K / Real.log 2)) * K ≤ T)
    {h : ι → ℕ} (hh : ∀ i, X.height i = h i)
    {p : ι → ℤ} {q : ι → ℕ} (hq : ∀ i, 0 < q i) {H : ℝ}
    (hout : X.Approx (1 + 1 / (d : ℝ)) (fun i => (p i : ℝ) / q i) H) :
    (∀ i, (d : ℤ) * p i ≤ (((d : ℤ) + 1) * K - (d : ℤ) * h i) * q i) ↔ yes := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk' : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have he : (1 + 1 / (d : ℝ)) * K = ((d : ℝ) + 1) * K / d := by
    rw [← div_mul_eq_mul_div, add_div, div_self hd'.ne']
  have test (i : ι) :
      (d : ℤ) * p i ≤ (((d : ℤ) + 1) * K - (d : ℤ) * h i) * q i ↔
      (p i : ℝ) / q i + X.height i ≤ (1 + 1 / (d : ℝ)) * K := by
    rw [hh i, Rat.cast_natCast, he, le_div_iff₀ hd', mul_comm _ (d : ℝ), mul_add,
      ← le_sub_iff_add_le, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (hq i))]
    norm_cast
  constructor
  · intro htest
    by_contra hn
    have hf : X.Feasible ((1 + 1 / (d : ℝ)) * K) :=
      ⟨_, by
        refine ⟨?_, hout.1.bottom, fun i => (test i).mp (htest i), hout.1.sep⟩
        rw [← Rat.cast_natCast K, ← hpeak]
        exact mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one hd'.le))
          (Rat.cast_nonneg.mpr X.peak_nonneg)⟩
    exact (not_lt_of_ge (hno hn _ hf)) (mul_lt_mul_of_pos_right (add_lt_add_right hsep 1) hk')
  · intro hy i
    exact (test i).mpr ((hout.1.top i).trans (hout.2 _ (hyes hy)))

end DSA.Hardness
