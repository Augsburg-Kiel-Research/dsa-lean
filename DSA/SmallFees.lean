/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallGroup

@[expose] public section

/-!
# Summing the grouping fees

A regular denominator contributes one output height B/(cd) with both
c,d at least q. Even in the exceptional case c is at least q. The
auxiliary denominator lemma is used only for the number of exceptions.
-/
namespace DSA.Box.Fine
open DSA.Small (domain exceptions factors)
open Finset

def baseFee (q : ℕ) (h : ℚ) := price (q^3) * height q h
def logs (q : ℕ) : ℚ := (q.log2:ℚ)+1

variable {q d m : ℕ} {h : ℚ}

theorem logs_one (q : ℕ) : 1 ≤ logs q := by unfold logs; simp

theorem base_nonneg (hq : 2 ≤ q) (hh : 0 < h) : 0 ≤ baseFee q h := by
  have := height_pos hq hh
  unfold baseFee price
  positivity

theorem fee_nonneg (hq : 2 ≤ q) (hh : 0 < h) (hm : m ∈ domain q) : 0 ≤ fee q h m := by
  have hk := key_bounds hq hm
  have := pair_pos hq hh hk.2.2.2 (Small.mem_interval.mpr hk.2.2.1)
  unfold fee price
  positivity

theorem restore (hq : 2 ≤ q) (hm : m ∈ domain q) (h : ℚ) :
    (endKey q m:ℚ) * midKey q m * fee q h m = baseFee q h := by
  have hk := key_bounds hq hm
  unfold fee baseFee
  rw [show (endKey q m:ℚ) * midKey q m *
        (price (q^3) * pair q h (endKey q m) (midKey q m)) =
      price (q^3) * (endKey q m * (midKey q m * pair q h (endKey q m) (midKey q m))) by ring,
    pair_eq hq (Small.mem_interval.mpr hk.2.2.1), last_eq hq hk.2.2.2]

theorem fee_small (hq : 2 ≤ q) (hh : 0 < h) (hm : m ∈ domain q) (he : m ∉ exceptions q) :
    (q:ℚ)^2 * fee q h m ≤ baseFee q h := by
  obtain ⟨_,hc,hd⟩ := Small.regular_bound hq hm he
  rw [← restore hq hm]
  apply mul_le_mul_of_nonneg_right _ (fee_nonneg hq hh hm)
  rw [pow_two]
  exact_mod_cast Nat.mul_le_mul (Small.mem_factors.mp hd).1 (Small.mem_factors.mp hc).1

theorem fee_large (hq : 2 ≤ q) (hh : 0 < h) (hm : m ∈ domain q) :
    (q:ℚ) * fee q h m ≤ baseFee q h := by
  have hk := key_bounds hq hm
  rw [← restore hq hm]
  apply mul_le_mul_of_nonneg_right _ (fee_nonneg hq hh hm)
  exact_mod_cast (Small.mem_factors.mp hk.2.2.1).1.trans
    (Nat.le_mul_of_pos_left _ (end_bounds hq hk.2.2.2).1)

theorem fee_sum (hq : 2 ≤ q) (hh : 0 < h) :
    (∑ m ∈ domain q, fee q h m) ≤ 2000000004 * q * logs q ^ 3 * baseFee q h := by
  have hq0 : 0 < q := by omega
  have hp := base_nonneg hq hh
  have he : exceptions q ⊆ domain q := filter_subset _ _
  have small : (∑ m ∈ domain q \ exceptions q, fee q h m) ≤ 4*q*baseFee q h := by
    have hc : ((domain q \ exceptions q).card:ℚ) ≤ 4*(q:ℚ)^3 := by
      exact_mod_cast (card_le_card (sdiff_subset.trans (show domain q ⊆ range (4*q^3)
        from filter_subset _ _))).trans_eq (card_range _)
    apply (mul_le_mul_iff_right₀ (show 0 < (q:ℚ)^2 by positivity)).mp
    rw [mul_sum]
    apply (sum_le_card_nsmul _ _ (baseFee q h)
      (fun m hm => fee_small hq hh (mem_sdiff.mp hm).1 (mem_sdiff.mp hm).2)).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc hp).trans (le_of_eq (by ring))
  have large : (∑ m ∈ exceptions q, fee q h m) ≤ 2000000000*q*logs q^3*baseFee q h := by
    have hc : ((exceptions q).card:ℚ) ≤ 2000000000*(q:ℚ)^2*logs q^3 := by
      unfold logs
      exact_mod_cast Small.exceptions_size hq
    apply (mul_le_mul_iff_right₀ (show 0 < (q:ℚ) by positivity)).mp
    rw [mul_sum]
    apply (sum_le_card_nsmul _ _ (baseFee q h) (fun m hm => fee_large hq hh (he hm))).trans
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc hp).trans (le_of_eq (by ring))
  rw [← sum_sdiff he]
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (logs_one q) (n := 3))
    (show 0 ≤ (q:ℚ) * baseFee q h by positivity)
  linarith

theorem mid_sum (hq : 2 ≤ q) (hh : 0 < h) :
    (∑ d ∈ endSet q, ∑ _c ∈ factors q, price (q^3) * last q h d) ≤
      2*q*baseFee q h := by
  have hne : 1 ∉ factors q := fun h => by have := (Small.mem_factors.mp h).1; omega
  have hp := base_nonneg hq hh
  rw [endSet,sum_insert hne]
  simp only [sum_const,Small.factors_size,nsmul_eq_mul]
  have he : last q h 1 = height q h := by simp [last]
  rw [he]
  have hr : (∑ d ∈ factors q, (q:ℚ) * (price (q^3) * last q h d)) ≤ q * baseFee q h := by
    have hu (d : ℕ) (hd : d ∈ factors q) : (q:ℚ) * (price (q^3) * last q h d) ≤ baseFee q h := by
      have hh' : d ∈ ends q := List.mem_cons_of_mem _ (Small.mem_interval.mpr hd)
      have := last_pos hq hh hh'
      apply (mul_le_mul_of_nonneg_right (show (q:ℚ) ≤ d by
        exact_mod_cast (Small.mem_factors.mp hd).1) (by unfold price; positivity)).trans
      rw [mul_left_comm,last_eq hq hh']
      exact le_rfl
    simpa [Small.factors_size,nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hu
  change (q:ℚ)*baseFee q h + _ ≤ _
  linarith

theorem factor_two (hp : 8 ≤ q) : factor q ≤ 2 := by
  have h : (8:ℚ) ≤ q := by exact_mod_cast hp
  unfold factor
  have h' : (2:ℚ)/q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

theorem middle_sum (hq : 2 ≤ q) (hh : 0 < h) :
    (∑ d ∈ endSet q, middleFee q h d) ≤ 4000000010*q*logs q^3*baseFee q h := by
  have hs (m : ℕ) (hm : m ∈ domain q) : endKey q m ∈ endSet q := by
    rw [← ends_set]
    exact List.mem_toFinset.mpr (key_bounds hq hm).2.2.2
  unfold middleFee byEnd
  rw [sum_add_distrib,← mul_sum _ _ (factor (q^3)),sum_fiberwise_of_maps_to hs]
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (logs_one q) (n := 3))
    (mul_nonneg (Nat.cast_nonneg (α := ℚ) q) (base_nonneg hq hh))
  have hp := mul_le_mul_of_nonneg_right (factor_two (cube hq))
    (sum_nonneg fun m hm => fee_nonneg hq hh hm)
  linarith [mid_sum hq hh,fee_sum hq hh]

theorem final_sum (hq : 2 ≤ q) (hh : 0 < h) :
    finalFee q h ≤ 9000000000*q*logs q^3*baseFee q h := by
  have he : (endSet q).card ≤ 2*q := by
    apply (card_insert_le _ _).trans
    rw [Small.factors_size]
    omega
  have hp := base_nonneg hq hh
  have hl := logs_one q
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n := 3))
    (mul_nonneg (Nat.cast_nonneg (α := ℚ) q) hp)
  have hg := mul_le_mul_of_nonneg_right (show ((endSet q).card:ℚ) ≤ 2*q by exact_mod_cast he) hp
  have hm := mul_le_mul_of_nonneg_left (middle_sum hq hh)
    (show 0 ≤ factor (q^3) by unfold factor; positivity)
  have h₁ := mul_le_mul_of_nonneg_right (factor_two (cube hq))
    (show 0 ≤ 4000000010*q*logs q^3*baseFee q h by positivity)
  unfold finalFee
  rw [sum_const,nsmul_eq_mul]
  change _ + (endSet q).card * baseFee q h ≤ _
  linarith [show 0 ≤ (q:ℚ)*logs q^3*baseFee q h by positivity]

end DSA.Box.Fine
