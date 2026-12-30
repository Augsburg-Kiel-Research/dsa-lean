/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchParameters
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Thresholds for the two integer sweeps

The maximum exponent and the ratio of T to u are independent
of the number of cells. The exponent is computed by an integer
ceiling followed by a ceiling logarithm.
-/
namespace DSA.Join.BatchPair
open Batch

variable (p : Params)

def cutoff := 2*p.W/p.a
def half := p.u/2
def level (h : ℚ) := Nat.clog 2 ⌈h/half p⌉₊
def depth := level p (2*cutoff p)

theorem half_pos : 0 < half p := div_pos p.up (by decide)
theorem cut_pos : 0 < cutoff p := div_pos (by linarith [p.wp]) p.pos

theorem small_cut : p.V ≤ cutoff p := by
  have hh := p.qv (k := 1) p.queues
  simp only [Nat.cast_one,one_mul] at hh
  apply hh.trans
  rw [cutoff,le_div_iff₀ p.pos]
  have h : p.a^2 ≤ 64 := by nlinarith [p.pos,p.lim]
  linarith [mul_le_mul_of_nonneg_right h p.wp.le]

theorem ratio : cutoff p/p.u = 128*p.Q/p.a^3 := by
  have := p.queues
  have := p.pos
  have := p.wp
  unfold cutoff Params.u Params.B
  field_simp
  ring

theorem min_peak : 1/cutoff p = p.a*p.M/2 := by
  have := p.count
  have := p.pos
  unfold cutoff Params.W
  field_simp

theorem depth_eq : depth p = Nat.clog 2 ⌈512*p.Q/p.a^3⌉₊ := by
  have he : 2*cutoff p/half p = 512*p.Q/p.a^3 := by
    calc
      _ = 4*(cutoff p/p.u) := by unfold half; ring
      _ = _ := by rw [ratio]; ring
  rw [depth,level,he]

theorem depth_pos : 0 < depth p := by
  apply Nat.clog_pos (by decide)
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one,lt_div_iff₀ (half_pos p),one_mul,half]
  linarith [p.uv,small_cut p,p.up]

theorem level_le {x : ℚ} {n : ℕ} : level p x ≤ n ↔ x/2^n ≤ half p := by
  rw [level,Nat.clog_le_iff_le_pow (by decide),Nat.ceil_le,Nat.cast_pow,Nat.cast_ofNat,
    div_le_iff₀ (half_pos p),div_le_iff₀ (by positivity),mul_comm]

theorem first {x : ℚ} (h : p.u ≤ x) :
    0 < level p x ∧ half p/2 < x/2^level p x ∧ x/2^level p x ≤ half p := by
  have hn : 0 < level p x := by
    refine lt_of_not_ge ?_
    rw [level_le,pow_zero,div_one,half]
    linarith [p.up]
  refine ⟨hn,?_,(level_le p).mp le_rfl⟩
  have hl := mt (level_le p (x := x) (n := level p x - 1)).mpr
    (not_le.mpr (Nat.sub_lt hn (by decide)))
  have he : 2^level p x = (2:ℚ)^(level p x - 1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [he,← div_div]
  exact div_lt_div_of_pos_right (not_le.mp hl) (by norm_num)

end DSA.Join.BatchPair
