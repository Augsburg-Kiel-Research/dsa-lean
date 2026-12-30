/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchPeak
public import DSA.BatchGrid

@[expose] public section

/-!
# Parameters and the two independent bounds for a sweep

D is the ceiling of P. The live count grows linearly in D, whereas
the rounded peak grows quadratically. The two play different roles.
-/
namespace DSA.Batch

structure Params where
  a : ℚ
  Q : ℕ
  M : ℕ
  pos : 0 < a
  lim : a ≤ 1/100
  queues : 0 < Q
  count : 0 < M

namespace Params

variable (p : Params)

def W := 1/(p.M:ℚ)
def B := p.a*p.W/(64*p.Q)
def V := (1+p.a)*p.B
def u := p.a*p.B
def g := p.a*p.u
def P := (p.Q:ℚ)*p.M/p.a^2
def D := ⌈p.P⌉₊

theorem M1 : 1 ≤ (p.M:ℚ) := by exact_mod_cast p.count
theorem Q1 : 1 ≤ (p.Q:ℚ) := by exact_mod_cast p.queues
theorem wp : 0 < p.W := one_div_pos.mpr (Nat.cast_pos.mpr p.count)
theorem wl : p.W ≤ 1 := (div_le_iff₀ (Nat.cast_pos.mpr p.count)).mpr (by simpa using p.M1)
theorem bp : 0 < p.B := div_pos (mul_pos p.pos p.wp) (mul_pos (by decide) (Nat.cast_pos.mpr p.queues))
theorem vp : 0 < p.V := mul_pos (by linarith [p.pos]) p.bp
theorem up : 0 < p.u := mul_pos p.pos p.bp
theorem gp : 0 < p.g := mul_pos p.pos p.up
theorem uv : p.u ≤ p.V := by unfold u V; linarith [p.bp]
theorem dp : 0 < p.D := by
  apply Nat.ceil_pos.mpr
  have := p.queues
  have := p.count
  have := p.pos
  unfold P
  positivity

theorem qv {k : ℕ} (hk : k ≤ p.Q) : (k:ℚ)*p.V ≤ p.a*p.W/32 := by
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) p.vp.le).trans
  have := p.queues
  have he : (p.Q:ℚ)*p.V = (1+p.a)*(p.a*p.W)/64 := by
    unfold V B
    field_simp
  rw [he]
  nlinarith [mul_nonneg (by linarith [p.lim] : 0 ≤ 1-p.a) (mul_pos p.pos p.wp).le]

theorem budget : 1 ≤ p.a*p.D := by
  have hp := p.pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil p.P) hp.le)
  unfold P
  field_simp
  exact (by linarith [p.lim] : p.a ≤ 1).trans (one_le_mul_of_one_le_of_one_le p.Q1 p.M1)

theorem live : (2:ℚ) ≤ ↑(128*p.D)*p.u := by
  have hp := p.pos
  have hq := p.queues
  have hm := p.count
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.le_ceil p.P)
    (by norm_num : (0:ℚ) ≤ 128)) p.up.le)
  unfold P u B W
  field_simp
  norm_num

theorem height : (1+p.a)/p.g * 2 ≤ ↑(256*p.D^2 : ℕ) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ p.gp,g]
  push_cast
  have hf : 2*2 ≤ 2*((128:ℚ)*p.D*p.u)*(p.a*p.D) := by
    have hh := p.live
    push_cast at hh
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 2)).trans
      (le_mul_of_one_le_right (by linarith) p.budget)
  nlinarith [p.lim]

end Params
end DSA.Batch
