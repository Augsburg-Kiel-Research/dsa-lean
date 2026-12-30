/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThreeOrder

@[expose] public section

/-!
# Choosing the accuracy for a fixed box height

For a unit instance of peak K, balance the excess 2K/s against the
additive loss of the two-ledger construction. The dependence on b
is kept explicit. All estimates use integer arithmetic.
-/

namespace DSA.Box.Fine.Fixed
open Three (order_ge_two order_bounds)

def constant (b : ℕ) := 2 + 24*b*(16+2*b.log2)*16

def allowance (b K : ℕ) := constant b * K / Three.accuracy K.log2

variable {b K s : ℕ}

theorem log_cost (hb : 0 < b) (hs : 0 < s) :
    10 + 2*(b*s*s).log2 ≤ (16+2*b.log2)*(s.log2+1) := by
  have hm := Nat.mul_pos (Nat.mul_pos hb hs) hs
  have hu : b*s*s ≤ 2^(b.log2+1+(s.log2+1)+(s.log2+1)) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_log2_self.le Nat.lt_log2_self.le) Nat.lt_log2_self.le
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le hm.ne').trans hu)
  rw [Nat.mul_succ]
  have hl := Nat.mul_le_mul_right s.log2 (show 16 ≤ 16+2*b.log2 by omega)
  omega

theorem cost (hb : 0 < b) (hk : 0 < K) :
    let s := Three.accuracy K.log2
    2*K + s*loss b s ≤ constant b*K := by
  let s := Three.accuracy K.log2
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two _)
  have he : s^2*(s.log2+1) ≤ 16*K := (order_bounds _).2.trans
    (Nat.mul_le_mul_left _ (Nat.log2_self_le hk.ne'))
  rw [constant,add_mul]
  apply Nat.add_le_add_left
  rw [loss_eq]
  calc
    _ ≤ s*(24*b*s*((16+2*b.log2)*(s.log2+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (log_cost hb hs))
    _ = 24*b*(16+2*b.log2)*(s^2*(s.log2+1)) := by ring
    _ ≤ 24*b*(16+2*b.log2)*(16*K) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

theorem squared (b K : ℕ) :
    allowance b K ^ 2 ≤ constant b ^ 2 * K * (2*K).log2 := by
  let s := Three.accuracy K.log2
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (order_ge_two _)
  have hl : K ≤ s^2*(K.log2+1) := Nat.lt_log2_self.le.trans (order_bounds _).1
  by_cases hk : K = 0
  · simp [allowance,hk]
  have hu : K.log2+1 ≤ (2*K).log2 := by
    by_contra! h
    have hh := (Nat.log2_lt (by omega : 2*K ≠ 0)).mp h
    rw [pow_succ'] at hh
    have := Nat.log2_self_le hk
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hs (n := 2))
  calc
    _ = (s*allowance b K)^2 := (mul_pow ..).symm
    _ ≤ (constant b*K)^2 := Nat.pow_le_pow_left (Nat.mul_div_le _ _) _
    _ = constant b^2 * K * K := by ring
    _ ≤ constant b^2 * K * (s^2*(2*K).log2) :=
      Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

end DSA.Box.Fine.Fixed
