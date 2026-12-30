/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineFactor
public import DSA.PeakRAMInitInput
public import DSA.RAMPadding
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

variable {n d L l k : ℕ}

theorem w_le (i : ℕ) (hi : i ≤ 303) (L d : ℕ) : width L d ^ i ≤ width L d ^ 303 :=
  Nat.pow_le_pow_right (width_pos L d) hi

theorem no_extra (h : n ≤ L) (hk : k ≤ 303) (d : ℕ) :
    (n+1)*width L d ^ k ≤ cap L d :=
  Nat.mul_le_mul ((Nat.succ_le_succ h).trans (length_le L d)) (w_le k hk L d)

theorem job_le (h : n ≤ L) (d : ℕ) : n+1 ≤ cap L d :=
  ((Nat.succ_le_succ h).trans (length_le L d)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (width_pos L d)))

def padRate := 1000*penalty Sorting.Padding.program + 1

theorem pad_le (hl : l ≤ L) (d : ℕ) : Sorting.Padding.time l ≤ padRate * cap L d := by
  have he : ell l ≤ ell L := Nat.add_le_add_right (Height.log_mono (Nat.succ_le_succ hl)) _
  have hx := (Nat.mul_le_mul_left (l+1)
    (Nat.pow_le_pow_left (he.trans (ell_le L d)) 3)).trans (no_extra hl (by decide) d)
  rw [Sorting.Padding.time,timeBound,padRate,add_mul,one_mul,mul_assoc 1000,mul_right_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (cap_pos L d)

theorem sort_le (L : ℕ) (hd : 0 < d) : Order.fullTime L d ≤ Order.constant*cap L d := by
  apply Nat.mul_le_mul_left
  rw [Order.lengthScale,mul_comm (d^25),mul_assoc]
  have hs := Nat.mul_le_mul (Nat.pow_le_pow_left ((d_le hd).trans (R_le L d)) 25)
    (Nat.pow_le_pow_left (ell_le L d) 5)
  rw [← pow_add] at hs
  exact (Nat.mul_le_mul_left _ hs).trans (no_extra le_rfl (by decide) d)

theorem search_le (h : n ≤ L) (d : ℕ) :
    Restore.searchTime n d ≤ Order.integerConstant * cap L d := by
  have hi := (Order.size_bound h).trans (ell_le L d)
  rw [Restore.searchTime,mul_assoc Order.integerConstant _ (n+1),mul_assoc Order.integerConstant]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))
    ((Nat.pow_le_pow_left hi 4).trans (w_le _ (by decide) _ _)))

theorem grid_bound (hd : 0 < d) : Init.q d ≤ R d ∧ Init.rows d ≤ 2*R d := by
  have ht : Init.q d ^ 40 ≤ R d :=
    (Parameters.tiny_le (Restore.large hd)).trans (bits_le hd)
  exact ⟨(Nat.le_self_pow (by decide) _).trans ht,
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Init.positive hd) (by decide)).trans ht)⟩

theorem span_bound (h : n ≤ L) (hd : 0 < d) :
    Exact.span (Init.bound n d) ≤ 3000000*width L d := by
  have hw := width_pos L d
  have he := (Order.size_bound h).trans (ell_le L d)
  have hg := (power_le hd).trans (R_le L d)
  apply (Init.span_le n d).trans
  omega

theorem back_width (h : n ≤ L) (hd : 0 < d) :
    Restore.width n (Restore.degree d) (Init.bound n d) ≤ 4000000*width L d := by
  have hw := width_pos L d
  have he := (Order.size_bound h).trans (ell_le L d)
  have hg := (power_le hd).trans (R_le L d)
  have hh := span_bound h hd
  rw [Restore.width,Restore.degree,precision_eq,precision]
  unfold Exact.span at hh
  omega

def backRate := Restore.constant * 4000000^3

theorem back_le (h : n ≤ L) (hd : 0 < d) :
    Restore.work n d (Init.bound n d) ≤ backRate * cap L d := by
  have hi := Nat.pow_le_pow_left (back_width h hd) 3
  rw [mul_pow] at hi
  apply (Nat.mul_le_mul_left (Restore.constant * (n+1)) hi).trans
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left (Restore.constant * 4000000^3) (no_extra h (by decide : 3 ≤ 303) d)

end DSA.RAM.Peak.Pipeline
