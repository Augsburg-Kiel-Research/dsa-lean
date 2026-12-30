/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThree
public import DSA.BoxPack

@[expose] public section

/-!
# Balancing the two terms for the three-height case
-/
namespace DSA.Box.Fine.Three
open Algorithm (level splice place)

def accuracy (k : ℕ) := 2 ^ (1 + (k-(k+1).log2)/2)

theorem order_ge_two (k : ℕ) : 2 ≤ accuracy k := by
  simpa only [pow_one,accuracy] using Nat.pow_le_pow_right (n := 2) (by decide)
    (show 1 ≤ 1 + (k-(k+1).log2)/2 by omega)

theorem order_bounds (k : ℕ) :
    2^(k+1) ≤ accuracy k ^ 2 * (k+1) ∧
    accuracy k ^ 2 * ((accuracy k).log2+1) ≤ 16 * 2^k := by
  let e := (k+1).log2
  have he : e < k+1 := (Nat.log2_lt (Nat.succ_ne_zero k)).mpr Nat.lt_two_pow_self
  have he' : 2^e ≤ k+1 := Nat.log2_self_le (Nat.succ_ne_zero k)
  have he'' : k+1 < 2^(e+1) := Nat.lt_log2_self
  let j := 1 + (k-e)/2
  change 2^(k+1) ≤ (2^j)^2 * (k+1) ∧ (2^j)^2 * ((2^j).log2+1) ≤ _
  rw [Nat.log2_two_pow,← pow_mul]
  constructor
  · apply le_trans _ (Nat.mul_le_mul_left _ he')
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    omega
  · have hj : j+1 ≤ 2^(e+2) := by
      rw [pow_succ]
      unfold j
      omega
    apply (Nat.mul_le_mul_left _ hj).trans
    rw [← pow_add,show 16 = (2:ℕ)^4 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    omega


variable {L h : ℚ}

theorem order_ratio (hh : 0 < h) (hl : h ≤ L) :
    let k := level L h
    let p : ℚ := accuracy k
    L ≤ p^2 * (k+1) * h ∧ p^2 * ((accuracy k).log2+1) * h ≤ 16*L := by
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
      (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 16))


def excess (L : ℚ) := 150000*L / accuracy (level L 1)

theorem excess_bound (hl : 1 ≤ L) :
    let s := accuracy (level L 1)
    factor s * L + 3*fee s ≤ L + excess L := by
  let k := level L 1
  let s := accuracy k
  have hs : (0:ℚ) < s := by exact_mod_cast (show 0 < accuracy k by have := order_ge_two k; omega)
  have hv : (s:ℚ)^2 * logs s ≤ 16*L := by
    simpa only [s,k,logs,mul_one] using (order_ratio (by norm_num : (0:ℚ)<1) hl).2
  have ha : 3*fee s * s ≤ (3*2880)*16*L := by
    calc
      _ = 3*2880*((s:ℚ)^2*logs s) := by unfold fee; ring
      _ ≤ _ := by rw [mul_assoc (3*2880:ℚ)]; gcongr
  change (1+2/(s:ℚ))*L + 3*fee s ≤ L + 150000*L/(s:ℚ)
  rw [add_mul,one_mul,add_assoc]
  apply add_le_add_right
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
  linarith

theorem excess_square (hl : 1 ≤ L) :
    excess L ^ 2 ≤ 150000^2 * L * (level L 1 + 1) := by
  let k := level L 1
  let s := accuracy k
  have hs : (0:ℚ) < s := by exact_mod_cast (show 0 < accuracy k by have := order_ge_two k; omega)
  have hv : L ≤ (s:ℚ)^2 * (k+1) := by
    simpa only [mul_one] using (order_ratio (by norm_num : (0:ℚ)<1) hl).1
  have hL : 0 < L := by linarith
  unfold excess
  rw [div_pow,div_le_iff₀ (pow_pos hs 2)]
  calc
    _ = 150000^2 * L * L := by ring
    _ ≤ 150000^2 * L * ((s:ℚ)^2 * (k+1)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by unfold s k; ring

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {xs : List ι}

def pack (X : Instance ι) (L : ℚ) (xs : List ι) :=
  let v := groups X (accuracy (level L 1)) xs
  splice X 6 v.groups v.offset

theorem pack_bound (hl : 1 ≤ L) (hn : xs.Nodup) (hx : ∀ i ∈ xs, Class (X.height i))
    (ha : ∀ t, amount X xs t ≤ L) :
    Inside X (L+excess L) xs (pack X L xs) := by
  have hs := order_ge_two (level L 1)
  have hp := groups_spec hs hn hx
  have hl' : 0 < L := by linarith
  apply place hp.good (by norm_num) (by unfold excess; positivity)
  intro t
  exact (hp.load t).trans ((add_le_add_left (mul_le_mul_of_nonneg_left (ha t)
    (by unfold factor; positivity)) _).trans (excess_bound hl))

end DSA.Box.Fine.Three
