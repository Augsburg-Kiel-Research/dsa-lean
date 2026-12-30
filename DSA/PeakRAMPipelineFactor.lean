/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineWire
public import DSA.PeakRAMRestoreSolver
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! Bit estimates for an entire chain. The factor R dominates the
reciprocal parameters. The exact sweep uses 2^R. In particular taking
a fixed power of the logarithm of the time does not create another
exponential in d. -/

set_option exponentiation.threshold 512
variable {n d L C t : ℕ}

def R (d : ℕ) := Near.factor Restore.searchExponent d
def ell (L : ℕ) := (L+1).log2+2
def width (L d : ℕ) := R d * ell L
def weight (L d : ℕ) := 2^R d * (L+1)
def cap (L d : ℕ) := weight L d * width L d ^ 303
def billed (t : ℕ) := 16384*(t+1)*(t.size+1)^3
def exponent := Restore.searchExponent + 9
def coefficient (C : ℕ) := 16384*(C+1)*(C.size+3020)^3
def time (C L d : ℕ) :=
  coefficient C * 2^Near.factor exponent d * (L+1)*ell L^306

theorem R_pos (d : ℕ) : 0 < R d := Nat.pow_pos (by decide)
theorem ell_pos (L : ℕ) : 0 < ell L := Nat.succ_pos _
theorem width_pos (L d : ℕ) : 0 < width L d := Nat.mul_pos (R_pos d) (ell_pos L)
theorem weight_pos (L d : ℕ) : 0 < weight L d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
theorem cap_pos (L d : ℕ) : 0 < cap L d := Nat.mul_pos (weight_pos L d) (Nat.pow_pos (width_pos L d))

theorem ell_le (L d : ℕ) : ell L ≤ width L d := Nat.le_mul_of_pos_left _ (R_pos d)
theorem R_le (L d : ℕ) : R d ≤ width L d := Nat.le_mul_of_pos_right _ (ell_pos L)
theorem length_le (L d : ℕ) : L+1 ≤ weight L d :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem log_degree (hd : 0 < d) :
    (Restore.degree d).log2 ≤ d.log2+15 := by
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (D_pos (Restore.large hd)).ne',Nat.succ_eq_add_one,
    show d.log2+15+1 = 15+(d.log2+1) by omega,pow_add,Restore.degree,precision_eq]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide : 0 < 2^15)

theorem bits_le (hd : 0 < d) : 2^Parameters.bits (Restore.degree d) ≤ R d := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have he : Restore.degree d = 32768*d := precision_eq _
  have hx : (Restore.degree d).log2+1 ≤ 16*(d.log2+1) := by have := log_degree hd;omega
  apply (Nat.mul_le_mul_left _ hx).trans
  rw [he,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [← mul_assoc,mul_right_comm]
  exact Nat.mul_le_mul_right _ (by unfold Restore.searchExponent;decide)

theorem power_le (hd : 0 < d) : (32768*d)^6 ≤ R d := by
  have he : Restore.degree d = 32768*d := precision_eq _
  rw [← he]
  apply le_trans _ (bits_le hd)
  apply (Nat.pow_le_pow_left Nat.lt_log2_self.le 6).trans
  rw [← pow_mul,mul_comm]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_right _ (by have := Restore.large hd;omega)

theorem d_le (hd : 0 < d) : d ≤ R d :=
  (show d ≤ 32768*d by omega).trans
    ((Nat.le_self_pow (by decide : 6 ≠ 0) _).trans (power_le hd))

theorem volume_mul (x y : ℕ) : (x*y).size ≤ x.size+y.size+1 := by
  have hh := Exact.product x y
  rw [nat_bits,nat_bits,nat_bits] at hh
  omega

theorem volume_pow (x k : ℕ) : (x^k).size ≤ k*(x.size+1)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    have := volume_mul (x^k) x
    omega

theorem cap_width (ht : t ≤ C*cap L d) : t.size+1 ≤ (C.size+3020)*width L d := by
  let w := width L d
  have hw : 1 ≤ w := width_pos L d
  have hc : C.size ≤ C.size*w := Nat.le_mul_of_pos_right _ hw
  change C.size ≤ C.size*width L d at hc
  have he : (L+1).size ≤ ell L := (Nat.size_le.mpr Nat.lt_log2_self).trans (Nat.le_succ _)
  have hx := he.trans (ell_le L d)
  have hd := R_le L d
  have h₁ := volume_mul (2^R d) (L+1)
  rw [Nat.size_pow] at h₁
  have h₂ := volume_pow w 303
  have h₃ := volume_mul (weight L d) (w^303)
  have h₄ := volume_mul C (cap L d)
  have h₅ := Nat.size_le_size ht
  have h₆ : w.size ≤ w := Nat.size_le_self _
  rw [add_mul]
  change (weight L d).size ≤ _ at h₁
  change (cap L d).size ≤ _ at h₃
  omega

theorem absorb (hd : 0 < d) :
    2^R d * R d ^ 306 ≤ 2^Near.factor exponent d := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.lt_two_pow_self.le : R d ≤ 2^R d) 306)).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hp : 9 ≤ 9*d*(d.log2+1) :=
    (Nat.le_mul_of_pos_right 9 hd).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hu : 307 ≤ 2^(9*d*(d.log2+1)) := (by decide : 307 ≤ 2^9).trans hh
  rw [show R d + R d*306 = R d*307 by omega]
  apply (Nat.mul_le_mul_left _ hu).trans_eq
  unfold R Near.factor exponent
  rw [← pow_add,add_mul,add_mul]

theorem billed_le (hd : 0 < d) (ht : t ≤ C*cap L d) : billed t ≤ time C L d := by
  have hc : t+1 ≤ (C+1)*cap L d := by
    rw [add_mul,one_mul];exact Nat.add_le_add ht (cap_pos L d)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 16384 hc)
    (Nat.pow_le_pow_left (cap_width ht) 3)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left (coefficient C) (absorb hd))))
  unfold coefficient cap weight width
  rw [mul_pow,mul_pow,mul_pow]
  ring_nf
  exact le_rfl

end DSA.RAM.Peak.Pipeline
