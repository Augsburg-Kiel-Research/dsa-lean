/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderPrefix
public import DSA.PeakRAMOrderTime
public import DSA.RAMEndpointTime
@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! The two original input streams are measured in bits. All
rounding, sorting, routing and scaling costs use the same bound. -/

variable {n d L R A : ℕ}

def peakPrefix := 28800*penalty Height.prefixCode.program + 1
def orderFactor := coefficient peakCode.program * 2 * 16^4 * 32768^25
def compactFactor := fixed * 16^3 * 32768^23
def rankFactor := Sorting.Ranks.factor * (16*4^5)

def constant := rankFactor + Height.coefficient * 2^3 + peakPrefix * 24^3 +
  orderFactor + compactFactor
def lengthScale (L d : ℕ) := d^25 * (L+1) * ((L+1).log2+2)^5
def fullTime (L d : ℕ) := constant * lengthScale L d
def bill (n R A d : ℕ) := Sorting.Ranks.time R + Height.time A d +
  Height.prefixTime A d + time peakCode.program n (32*n*d) (precision d) + work d n

theorem size_bound {i : ℕ} (h : i ≤ L) : i.size+1 ≤ (L+1).log2+2 := by
  apply Nat.succ_le_succ
  exact Nat.size_le.mpr ((Nat.le_succ_of_le h).trans_lt Nat.lt_log2_self)

theorem order_time (hd : 0 < d) (hn : n ≤ L) :
    time peakCode.program n (32*n*d) (precision d) ≤ orderFactor * lengthScale L d := by
  have ht := height_bound n d hd
  have hp := large hd
  have hu := ht.trans (Nat.mul_le_mul_left _ (size_bound hn))
  have hg := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left (coefficient peakCode.program) (show precision d+1 ≤ 2*precision d by omega))
    (Nat.succ_le_succ hn)) (Nat.pow_le_pow_left hu 4)
  apply hg.trans
  calc
    _ = orderFactor * (d^25 * (L+1) * ((L+1).log2+2)^4) := by
      unfold orderFactor precision
      simp only [Nat.succ_eq_add_one]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by decide)))

theorem compact_time (hd : 0 < d) (hn : n ≤ L) :
    work d n ≤ compactFactor * lengthScale L d := by
  have ha := Nat.pow_le_pow_right hd (by decide : 23 ≤ 25)
  have hb := (Nat.pow_le_pow_left (size_bound hn) 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))
  rw [lengthScale,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.succ_le_succ hn)) hb

theorem ranks_time (hd : 0 < d) (hr : R ≤ L) :
    Sorting.Ranks.time R ≤ rankFactor * lengthScale L d := by
  have hh : R+1 ≤ d^25*(L+1) := (Nat.succ_le_succ hr).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hd))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hh (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Height.log_mono (Nat.succ_le_succ hr)) _) _))

theorem heights_time (hd : 0 < d) (ha : A ≤ L) :
    Height.time A d ≤ Height.coefficient * 2^3 * lengthScale L d := by
  have hh : d.size+1 ≤ 2*d := by
    have : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hl := Height.log_mono (Nat.le_succ_of_le ha)
  have hp := (Nat.pow_le_pow_left (Nat.add_le_add_right hl 2) 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))
  have hv : (d.size+1)^3 ≤ 2^3*d^25 :=
    (Nat.pow_le_pow_left hh 3).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide)))
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left Height.coefficient hv)
    (Nat.le_succ_of_le ha)) hp).trans_eq
  unfold lengthScale
  simp only [Nat.succ_eq_add_one]
  ring

theorem prefix_time (hd : 0 < d) (ha : A ≤ L) :
    Height.prefixTime A d ≤ peakPrefix * 24^3 * lengthScale L d := by
  have hm : Height.measure A d ≤ 24*d*((L+1).log2+2) := by
    have := size_bound ha
    have hz : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Height.measure
    nlinarith
  have hp := Nat.mul_le_mul (Nat.pow_le_pow_right hd (by decide : 3 ≤ 25))
    (Nat.pow_le_pow_right (by omega : 0 < (L+1).log2+2) (by decide : 3 ≤ 5))
  have hh : (Height.measure A d)^3 ≤ 24^3 * (d^25*((L+1).log2+2)^5) := by
    apply (Nat.pow_le_pow_left hm _).trans
    rw [mul_assoc,mul_pow]
    exact Nat.mul_le_mul_left _ (by rw [mul_pow];exact hp)
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left peakPrefix (Nat.succ_le_succ ha)) hh).trans_eq
  unfold lengthScale
  simp only [Nat.succ_eq_add_one]
  ring

theorem bill_le (hd : 0 < d) (hn : n ≤ R+A) : bill n R A d ≤ fullTime (R+A) d := by
  have hr := Nat.le_add_right R A
  have ha := Nat.le_add_left A R
  unfold fullTime constant bill
  simp only [add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (ranks_time hd hr) (heights_time hd ha)) (prefix_time hd ha))
      (order_time hd hn)) (compact_time hd hn)

end DSA.RAM.Peak.Order
