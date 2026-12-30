/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallPack

@[expose] public section

/-!
# Balancing the small-request errors

The dyadic order depends only on the bit length of the load-to-height
ratio. The eleventh-power estimate uses rational arithmetic throughout.
-/
namespace DSA.Box.Fine
open Algorithm (level)

def chooseOrder (k : ℕ) := 2 ^ (1 + (k-4*(k+1).log2)/11)

theorem order_ge_two (k : ℕ) : 2 ≤ chooseOrder k := by
  simpa only [pow_one,chooseOrder] using Nat.pow_le_pow_right (n := 2) (by decide)
    (show 1 ≤ 1 + (k-4*(k+1).log2)/11 by omega)

theorem order_le (k : ℕ) : chooseOrder k ≤ 2^(k+1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem order_bounds (k : ℕ) :
    2^(k+1) ≤ chooseOrder k ^ 11 * (k+1)^4 ∧
    chooseOrder k ^ 11 * ((chooseOrder k).log2+1)^4 ≤ 524288 * 2^k := by
  let e := (k+1).log2
  have he' : 2^e ≤ k+1 := Nat.log2_self_le (Nat.succ_ne_zero k)
  have he'' : k+1 < 2^(e+1) := Nat.lt_log2_self
  let j := 1 + (k-4*e)/11
  change 2^(k+1) ≤ (2^j)^11 * (k+1)^4 ∧ (2^j)^11 * ((2^j).log2+1)^4 ≤ _
  rw [Nat.log2_two_pow,← pow_mul]
  constructor
  · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he' 4))
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    omega
  · by_cases hh : 4*e ≤ k
    · have hj : j+1 ≤ 2^(e+2) := by
        rw [pow_succ]
        unfold j
        omega
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 4)).trans
      rw [← pow_mul,← pow_add,show 524288 = (2:ℕ)^19 by decide,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold j
      omega
    · have hj : j = 1 := by unfold j; omega
      rw [hj]
      have := Nat.one_le_pow k 2 (by decide)
      omega

variable {L h : ℚ}

theorem order_ratio (hh : 0 < h) (hl : h ≤ L) :
    let k := level L h
    let p : ℚ := chooseOrder k
    L ≤ p^11 * (k+1)^4 * h ∧ p^11 * ((chooseOrder k).log2+1)^4 * h ≤ 524288*L := by
  let k := level L h
  have hd : 1 ≤ L/h := (one_le_div hh).mpr hl
  have hn : 1 ≤ ⌊L/h⌋₊ := Nat.le_floor (by simpa using hd)
  have hlo : (2:ℚ)^k ≤ L/h :=
    (show (2:ℚ)^k ≤ (⌊L/h⌋₊ : ℚ) by
      exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hn)).trans (Nat.floor_le (by linarith))
  have hhi : L/h < (2:ℚ)^(k+1) := by
    exact_mod_cast (Nat.floor_lt (by linarith : 0 ≤ L/h)).mp
      (show ⌊L/h⌋₊ < 2^(k+1) from Nat.lt_log2_self)
  obtain ⟨hlow,hhigh⟩ := order_bounds k
  constructor
  · apply (div_le_iff₀ hh).mp
    exact hhi.le.trans (by exact_mod_cast hlow)
  · apply (le_div_iff₀ hh).mp
    rw [mul_div_assoc]
    exact le_trans (by exact_mod_cast hhigh)
      (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 524288))


def excess (L h : ℚ) : ℚ := 10^27*L / (chooseOrder (level L h):ℚ)^3

theorem excess_bound (hh : 0 < h) (hl : h ≤ L) :
    let q := chooseOrder (level L h)
    (1+54/(q:ℚ)^3)*L + error q h ≤ L + excess L h := by
  let k := level L h
  let q := chooseOrder k
  have ht := order_ge_two k
  have hq : (0:ℚ) < q := by exact_mod_cast (show 0 < chooseOrder k by omega)
  have hL := hh.trans_le hl
  have hv : (q:ℚ)^11 * logs q ^ 4 * h ≤ 524288*L := (order_ratio hh hl).2
  have ha : error q h * (q:ℚ)^3 ≤ (10^21)*524288*L := by
    calc
      _ = 10^21*((q:ℚ)^11*logs q^4*h) := by unfold error; ring
      _ ≤ _ := by rw [mul_assoc (10^21:ℚ)]; gcongr
  change (1+54/(q:ℚ)^3)*L + error q h ≤ L + 10^27*L/(q:ℚ)^3
  rw [add_mul,one_mul,add_assoc]
  apply add_le_add_right
  have hp := pow_pos hq 3
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

theorem excess_eleventh (hh : 0 < h) (hl : h ≤ L) :
    excess L h ^ 11 ≤ (10^27)^11 * h^3 * (level L h + 1)^12 * L^8 := by
  let k := level L h
  let q := chooseOrder k
  have ht := order_ge_two k
  have hq : (0:ℚ) < q := by exact_mod_cast (show 0 < chooseOrder k by omega)
  have hL := hh.trans_le hl
  have hv : L ≤ (q:ℚ)^11 * (k+1)^4 * h := (order_ratio hh hl).1
  unfold excess
  rw [div_pow,div_le_iff₀ (pow_pos (pow_pos hq 3) 11)]
  calc
    _ = (10^27)^11 * L^8 * L^3 := by ring
    _ ≤ (10^27)^11 * L^8 * ((q:ℚ)^11 * (k+1)^4 * h)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hv 3) (by positivity)
    _ = _ := by unfold q k; ring

end DSA.Box.Fine
