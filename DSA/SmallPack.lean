/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallFees
public import DSA.BoxPack

@[expose] public section

/-!
# Pointwise small-request packing for an arbitrary q

The multiplicative error is at most 54/q³. The additive error is at
most 10²¹ h q⁸ (1 + floor(log₂ q))⁴. All offsets are rational.
-/
namespace DSA.Box.Fine
open Algorithm (splice place)

variable {q p : ℕ} {h L : ℚ}

theorem log_cube (hq : 2 ≤ q) : logs (q^3) ≤ 4 * logs q := by
  have hp : q^3 ≠ 0 := by have := cube hq; omega
  have ht : q^3 ≤ 2^((q.log2+1)*3) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le 3
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le hp).trans ht)
  unfold logs
  exact_mod_cast (show (q^3).log2+1 ≤ 4*(q.log2+1) by omega)

def error (q : ℕ) (h : ℚ) : ℚ := 10^21 * h * (q:ℚ)^8 * logs q ^ 4

theorem error_bound (hq : 2 ≤ q) (hh : 0 < h) : finalFee q h ≤ error q h := by
  have hl := logs_one q
  apply (final_sum hq hh).trans
  have he : baseFee q h = (6000000000 * (q:ℚ)^3 * logs (q^3)) * (2*(q:ℚ)^4*h) := by
    simp [baseFee,price,logs,height,block]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_cube hq) (by positivity)) (by positivity))
      (by positivity)).trans
  unfold error
  linarith [show 0 ≤ h * (q:ℚ)^8 * logs q ^ 4 by positivity]

theorem overall_bound (hp : 8 ≤ p) : overall p ≤ 1 + 54 / (p:ℚ) := by
  have hp' : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have he (r : ℚ) (hr : 0 ≤ r) : factor p * (1+r/p) ≤ 1+(2+2*r)/p := by
    rw [mul_add,mul_one]
    apply (add_le_add_right (mul_le_mul_of_nonneg_right (factor_two hp)
      (div_nonneg hr hp'.le)) _).trans
    unfold factor
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left (he 12 (by norm_num))
    (show 0 ≤ factor p by unfold factor; positivity)).trans
  simpa only [show (2+2*(2+2*12):ℚ)=54 by norm_num] using he (2+2*12) (by norm_num)

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {xs : List ι}

theorem pointwise_bound (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) :
    Bound X (height q h) xs (pointwise X q h xs) (1 + 54/(q:ℚ)^3) (error q h) := by
  have hp := pointwise_spec hq hh hn hx
  refine ⟨hp.good,fun t => (hp.load t).trans
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (amount_nonneg X xs t)) (error_bound hq hh))⟩
  simpa using overall_bound (cube hq)

def pack (X : Instance ι) (q : ℕ) (h : ℚ) (xs : List ι) :=
  let v := pointwise X q h xs
  splice X (height q h) v.groups v.offset

theorem pack_bound (hq : 2 ≤ q) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) (ha : ∀ t, amount X xs t ≤ L) :
    Inside X ((1 + 54/(q:ℚ)^3) * L + error q h) xs (pack X q h xs) := by
  have hp := pointwise_bound hq hh hn hx
  have hl : 0 ≤ L := (amount_nonneg X xs 0).trans (ha 0)
  apply place hp.good (height_pos hq hh) (by unfold error; positivity)
  intro t
  exact (hp.load t).trans (add_le_add_left (mul_le_mul_of_nonneg_left (ha t) (by positivity)) _)

end DSA.Box.Fine
