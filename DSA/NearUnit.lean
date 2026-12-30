/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxChoiceTape
public import DSA.BitTime

@[expose] public section

/-!
# A common power of two for all heights and addresses

The dyadic unit is computed from the largest height, the number of
requests and the reciprocal accuracy rounded up. Using the next larger
power of two, even at equality, avoids testing exact powers of two.
-/
namespace DSA.Near
open Box.Algorithm

def lower (h : ℚ) : ℚ :=
  if 1 ≤ h then 2 ^ level h 1 else 1 / 2 ^ (level 1 h + 1)

def precision (n d : ℕ) := (8*n*d).log2 + 1

def unit (h : ℚ) (n d : ℕ) : ℚ :=
  lower h / 2 ^ precision n d

def exponent (h : ℚ) (n d : ℕ) : ℤ :=
  (if 1 ≤ h then (level h 1 : ℤ) else -((level 1 h + 1 : ℕ) : ℤ)) - precision n d

theorem dyadic (h : ℚ) (n d : ℕ) : unit h n d = 2 ^ exponent h n d := by
  rw [exponent,zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),zpow_natCast,unit,lower]
  split
  · rw [zpow_natCast]
  · rw [zpow_neg,zpow_natCast,one_div]

theorem lower_pos (h : ℚ) : 0 < lower h := by unfold lower; split <;> positivity

theorem unit_pos (h : ℚ) (n d : ℕ) : 0 < unit h n d :=
  div_pos (lower_pos _) (by positivity)

theorem power_bracket {x y : ℚ} (hy : 0 < y) (hxy : y ≤ x) :
    2 ^ level x y ≤ x/y ∧ x/y < 2 ^ (level x y + 1) := by
  have hd : 1 ≤ x/y := (one_le_div hy).mpr hxy
  have hn : 1 ≤ ⌊x/y⌋₊ := Nat.le_floor (by simpa using hd)
  refine ⟨le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ x/y)),?_⟩
  · exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hn)
  · exact_mod_cast (Nat.floor_lt (by linarith : 0 ≤ x/y)).mp
      (show ⌊x/y⌋₊ < 2^(level x y+1) from Nat.lt_log2_self)

theorem lower_bracket {h : ℚ} (hh : 0 < h) : lower h ≤ h ∧ h ≤ 2 * lower h := by
  unfold lower
  split
  · rename_i h1
    have H := power_bracket (by norm_num) h1
    rw [div_one,pow_succ,mul_comm _ (2:ℚ)] at H
    exact ⟨H.1,H.2.le⟩
  · rename_i h1
    obtain ⟨ha,hb⟩ := power_bracket hh (le_of_not_ge h1)
    rw [le_div_iff₀ hh] at ha
    rw [div_lt_iff₀ hh] at hb
    constructor
    · rw [div_le_iff₀' (by positivity)]
      exact hb.le
    · rw [← mul_div_assoc,le_div_iff₀' (by positivity),pow_succ]
      nlinarith

theorem precision_bounds {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    8*n*d ≤ 2 ^ precision n d ∧ 2 ^ precision n d ≤ 16*n*d := by
  refine ⟨Nat.lt_log2_self.le,?_⟩
  rw [precision,pow_succ]
  exact (Nat.mul_le_mul_right 2 (Nat.log2_self_le (by positivity : 8*n*d ≠ 0))).trans
    (by exact le_of_eq (by ring))

theorem error_bound {n d : ℕ} {h ε : ℚ} (hn : 0 < n) (hh : 0 < h)
    (he : 0 < ε) (hd : 1/ε ≤ d) :
    n * unit h n d ≤ ε/8 * h := by
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  have hw : (8:ℚ)*n*d ≤ 2 ^ precision n d := by exact_mod_cast (precision_bounds hn hd').1
  have ha : 1 ≤ (d:ℚ)*ε := (div_le_iff₀ he).mp hd
  rw [unit,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (n:ℚ) * h := mul_le_mul_of_nonneg_left (lower_bracket hh).1 (by positivity)
    _ ≤ (n:ℚ) * h * (d*ε) := le_mul_of_one_le_right (by positivity) ha
    _ = ε/8 * h * (8*n*d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

theorem integer_bound {n d : ℕ} {x h : ℚ} (hn : 0 < n) (hd : 0 < d) (hx : 0 < x)
    (hx' : x ≤ h) : ⌈x / unit h n d⌉₊ ≤ 32*n*d := by
  have hp := lower_pos h
  have hw : (2:ℚ) ^ precision n d ≤ 16*n*d := by exact_mod_cast (precision_bounds hn hd).2
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (unit_pos _ _ _),unit,← mul_div_assoc,le_div_iff₀ (by positivity)]
  push_cast
  apply (mul_le_mul (hx'.trans (lower_bracket (hx.trans_le hx')).2) hw
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end DSA.Near
