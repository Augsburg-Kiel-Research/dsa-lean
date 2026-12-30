/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCeiling
public import DSA.ReductionRoundSize

@[expose] public section

/-!
# Joining requests with identical lifetimes

Write k for the binary logarithm, rounded down, of K/s. The theorem
bounds the excess multiplied by k+1 by an absolute constant times
K times the binary length of k+1. This is the logarithmic estimate
with no asymptotic notation, valid down to K/s = 1.
-/

namespace DSA.Join
open Parameters Reduction

def divisor (k : ℕ) := 18350080000 * ((k+1).log2+1)
def precisionFor (k : ℕ) := k / divisor k
def index (K s : ℚ) := (⌊K/s⌋₊).log2
def constant : ℕ := 2 * factor * 18350080000

theorem divisor_pos (k : ℕ) : 0 < divisor k := by unfold divisor; positivity

theorem counts (k : ℕ) : precisionFor k * divisor k ≤ k ∧
    k+1 ≤ (precisionFor k+1) * divisor k := by
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  have ha := Nat.mod_add_div k (divisor k)
  have hb := Nat.mod_lt k (divisor_pos k)
  rw [precisionFor,add_mul,one_mul,mul_comm (k / _)]
  omega

theorem precision_bits (k : ℕ) (hm : 0 < precisionFor k) :
    bits (Sweep.D ((1/(precisionFor k:ℚ))/8)) ≤ k := by
  let m := precisionFor k
  have hd : Rounding.accuracy (1/(m:ℚ)) = m := by
    rw [Rounding.accuracy,one_div_one_div,Nat.ceil_natCast]
  have hx : m ≤ k := Nat.div_le_self _ _
  have hx' : m.log2 ≤ (k+1).log2 := Nat.le_of_lt_succ
    ((Nat.log2_lt hm.ne').mpr ((hx.trans (Nat.le_succ k)).trans_lt Nat.lt_log2_self))
  apply (digits_bound (degree_bound _)).trans
  rw [hd]
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right hx' 1)).trans
  exact le_trans (le_of_eq (by unfold divisor m; ring : 18350080000*m*((k+1).log2+1) =
    precisionFor k * divisor k)) (counts k).1

theorem threshold {K s : ℚ} (hs : 0 < s) (hk : s ≤ K)
    (hm : 0 < precisionFor (index K s)) :
    s ≤ tiny (Sweep.D ((1/(precisionFor (index K s):ℚ))/8)) * K := by
  let k := index K s
  let a := 1/(precisionFor k:ℚ)
  let d := Sweep.D (a/8)
  have he : 0 < a := by
    have hm' : 0 < precisionFor k := hm
    unfold a
    positivity
  have hd : 1024 ≤ d := precision_large he
  have hq : 1 ≤ K/s := (one_le_div hs).mpr hk
  have hn : 1 ≤ ⌊K/s⌋₊ := Nat.le_floor (by simpa using hq)
  have hv : (2:ℚ)^k ≤ K/s :=
    (show (2:ℚ)^k ≤ (⌊K/s⌋₊ : ℚ) by
      exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hn)).trans (Nat.floor_le (by linarith))
  have hb : (2:ℚ)^bits d ≤ K/s :=
    (pow_le_pow_right₀ (by norm_num) (precision_bits k hm)).trans hv
  have ha := (reach_two hd).trans (mul_le_mul_of_nonneg_left hb (tiny_pos hd).le)
  rw [← mul_div_assoc,le_div_iff₀ hs] at ha
  change s ≤ tiny d * K
  linarith

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {Y : Instance κ} {f : ι → κ} {s : ℚ}

theorem precision_gap (h : Formed X Y f) (hg : Limited X Y f s) (hs : 0 < s)
    (hk : s ≤ X.peak) :
    ((precisionFor (index X.peak s):ℝ)+1) * (opt Y - opt X) ≤ 2 * factor * (X.peak:ℝ) := by
  let m := precisionFor (index X.peak s)
  have hp := hs.trans_le hk
  have h₀ : 0 ≤ opt X := (Rat.cast_nonneg.mpr X.peak_nonneg).trans (peak_le_opt X)
  have hy : opt Y ≤ factor * (X.peak : ℝ) := by
    simpa only [h.peak] using (ceiling (X := Y) (hp.trans_eq h.peak.symm))
  have hm : (m:ℝ) * (opt Y-opt X) ≤ opt X := by
    by_cases hz : m = 0
    · simpa [hz] using h₀
    have hm := Nat.pos_of_ne_zero hz
    have ha := h.at_accuracy hp (by positivity : 0 < 1 / (m:ℚ)) hg (threshold hs hk hm)
    push_cast at ha
    rw [add_mul,one_mul,one_div,inv_mul_eq_div] at ha
    apply (le_div_iff₀' (by positivity : (0:ℝ) < m)).mp
    linarith
  change ((m:ℝ)+1)*(opt Y-opt X) ≤ _
  rw [add_mul,one_mul]
  linarith [ceiling hp]

/-- Unconditional upper bound on joining arbitrary disjoint groups of
identical lifetimes. The cap s applies only to nonsingleton groups. -/
theorem joining_upper (h : Formed X Y f) (hg : Limited X Y f s) (hs : 0 < s)
    (hk : s ≤ X.peak) :
    let k := index X.peak s
    0 ≤ opt Y - opt X ∧
      opt Y - opt X ≤ constant * (X.peak:ℝ) * ((k+1).log2 + 1) / ((k:ℝ)+1) := by
  let k := index X.peak s
  have hd : (k:ℝ)+1 ≤ ((precisionFor k:ℝ)+1) * (divisor k:ℝ) := by
    exact_mod_cast (counts k).2
  have hl := sub_nonneg.mpr h.monotone
  refine ⟨hl,(le_div_iff₀' (by positivity : (0:ℝ) < (k:ℝ)+1)).mpr ?_⟩
  apply (mul_le_mul_of_nonneg_right hd hl).trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (precision_gap h hg hs hk) (Nat.cast_nonneg (divisor k))).trans
  apply le_of_eq
  unfold divisor constant k
  push_cast
  ring

end DSA.Join
