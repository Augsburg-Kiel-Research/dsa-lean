/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearRank
public import DSA.RAMEndpoint

@[expose] public section

namespace DSA.RAM.Round

/-! For a shared exponent e, shifting every denominator by e bits
could be quadratic in the input length. When e reaches the bit length
of the numerator the answer is already one. In the other branch we
bound the shifted numerator by the result times the shifted denominator. -/

def top (a : ℕ) (e : ℤ) := a * 2 ^ (-e).toNat
def bot (b : ℕ) (e : ℤ) := b * 2 ^ e.toNat
def quotient (a b : ℕ) (e : ℤ) :=
  if (a.size:ℤ) ≤ e then 1 else (top a e - 1) / bot b e + 1

variable {a b k : ℕ} {e : ℤ} {x : ℚ}

theorem top_pos (ha : 0 < a) (e : ℤ) : 0 < top a e := by unfold top; positivity
theorem bot_pos (hb : 0 < b) (e : ℤ) : 0 < bot b e := by unfold bot; positivity

theorem top_small (h : (a.size:ℤ) ≤ e) (hb : 0 < b) : top a e < bot b e := by
  have hn : (-e).toNat = 0 := by omega
  rw [top,hn,pow_zero,mul_one,bot]
  exact ((Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide)
    (show a.size ≤ e.toNat by omega))).trans_le (Nat.le_mul_of_pos_left _ hb)

theorem quotient_le (ha : 0 < a) (hb : 0 < b) :
    quotient a b e ≤ k ↔ top a e ≤ k * bot b e := by
  have ht := top_pos ha e
  have hd := bot_pos hb e
  unfold quotient
  split
  · rename_i h
    constructor
    · exact fun hk => (top_small h hb).le.trans (Nat.le_mul_of_pos_left _ hk)
    · intro hk
      by_contra! h'
      rw [show k = 0 by omega,zero_mul] at hk
      omega
  · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hd]
    omega

theorem value (ha : 0 < a) (hb : 0 < b) (e : ℤ) :
    quotient a b e = ⌈((a:ℚ)/b) / 2^e⌉₊ := by
  have hh : ((a:ℚ)/b) / 2^e = (top a e:ℚ)/bot b e := by
    have hz : (2:ℚ)^e = 2^e.toNat / 2^(-e).toNat := by
      rw [← zpow_natCast,← zpow_natCast,← zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0)]
      congr 1
      omega
    rw [hz,top,bot,div_div_eq_mul_div,div_mul_eq_mul_div]
    push_cast
    ring
  rw [hh]
  apply eq_of_forall_ge_iff
  intro k
  rw [quotient_le ha hb,Nat.ceil_le,div_le_iff₀ (by exact_mod_cast bot_pos hb e)]
  norm_cast

theorem repr_pos (hx : 0 < x) : 0 < x.num ∧ x.num = (x.num.natAbs:ℤ) := by
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have hn : (0:ℚ) < x.num := by
    rw [← div_pos_iff_of_pos_right hd,Rat.num_div_den]
    exact hx
  have hp : 0 < x.num := by exact_mod_cast hn
  exact ⟨hp,by omega⟩

theorem output (hx : 0 < x) (e : ℤ) :
    quotient x.num.natAbs x.den e = ⌈x / 2^e⌉₊ := by
  obtain ⟨hn,ha⟩ := repr_pos hx
  rw [value (by omega : 0 < x.num.natAbs) x.den_pos]
  have hr := Rat.num_div_den x
  rw [ha,Int.cast_natCast] at hr
  rw [hr]

end DSA.RAM.Round
