/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinDepth

@[expose] public section

/-!
# Polynomial bounds for the refinement grid

A is an arbitrary integer upper bound for 1/a. All bounds below
hold even when A is larger than the smallest admissible value.
-/
namespace DSA.Join.BatchPair
open Batch

def maxRatio (Q A : ℕ) := 128*Q*A^3
def maxPieces (Q A : ℕ) := 8*maxRatio Q A
def maxSteps (Q A : ℕ) := Q * maxPieces Q A

variable {p : Params} {A : ℕ}

theorem precision (hA : 1/p.a ≤ (A:ℚ)) : 1 ≤ (A:ℚ)*p.a :=
  (div_le_iff₀ p.pos).mp hA

theorem precision_pos (hA : 1/p.a ≤ (A:ℚ)) : 0 < A :=
  Nat.cast_pos.mp ((one_div_pos.mpr p.pos).trans_le hA)

theorem ratio_le (hA : 1/p.a ≤ (A:ℚ)) : cutoff p/p.u ≤ maxRatio p.Q A := by
  rw [ratio,maxRatio,div_le_iff₀ (pow_pos p.pos _)]
  push_cast
  rw [mul_assoc (128*p.Q : ℚ),← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (precision hA))

theorem copies_le (hA : 1/p.a ≤ (A:ℚ)) : 2^depth p ≤ maxPieces p.Q A := by
  have hc : ⌈512*p.Q/p.a^3⌉₊ ≤ 4*maxRatio p.Q A := by
    apply Nat.ceil_le.mpr
    push_cast
    have hh := ratio_le hA
    rw [ratio] at hh
    rw [show (512:ℚ)*p.Q = 4*(128*p.Q) by ring,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hn := depth_pos p
  have hl : 2^(depth p - 1) < ⌈512*p.Q/p.a^3⌉₊ := by
    apply Nat.pow_lt_of_lt_clog
    rw [← depth_eq]
    exact Nat.sub_lt hn (by decide)
  have he : 2^depth p = 2^(depth p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [he,maxPieces]
  omega

theorem depth_le (hA : 1/p.a ≤ (A:ℚ)) : depth p ≤ maxPieces p.Q A :=
  (Nat.lt_pow_self (by decide : 1 < 2) (n := depth p)).le.trans (copies_le hA)

theorem steps_le (hA : 1/p.a ≤ (A:ℚ)) : p.Q*depth p ≤ maxSteps p.Q A :=
  Nat.mul_le_mul_left _ (depth_le hA)

theorem limit_le (hA : 1/p.a ≤ (A:ℚ)) : p.D ≤ p.Q*p.M*A^2 := by
  apply Nat.ceil_le.mpr
  rw [Params.P,div_le_iff₀ (pow_pos p.pos _)]
  push_cast
  rw [mul_assoc ((p.Q:ℚ)*p.M),← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (precision hA))

end DSA.Join.BatchPair
