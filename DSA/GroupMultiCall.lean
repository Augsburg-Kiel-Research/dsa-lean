/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupMultiWidth

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Data
set_option maxRecDepth 4096
open Box
variable {B W i j k n u x y a b : ℕ} (D : Data B W)


theorem Jle : D.J ≤ D.T := by
  have hh : D.s ≤ W := D.moderate.2.2.1
  exact (Nat.size_le_size hh).trans (by unfold T;omega)

theorem power_le {e : ℕ} (h : x ≤ u^a) : x^e ≤ u^(a*e) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h e

theorem unit (hk : k < 4*D.p) (hj : j < D.J) :
    unitRate W (rows k j) (D.strips j) ≤ D.T^120 := by
  have hx : W.size+2 ≤ D.T := by unfold T;omega
  have hh := D.Tlarge
  obtain ⟨hb,hs⟩ := D.params (by unfold T;omega : D.q ≤ D.T)
    (le_trans hj D.Jle : j+1 ≤ D.T) hk
  have ht : 2^100 ≤ D.T^12 :=
    (by decide : 2^100 ≤ 1000^12).trans (Nat.pow_le_pow_left hh 12)
  have ht₁ := times (times (times (Nat.pow_le_pow_left hx 8) ht)
    (power_le (e:=10) hb)) (power_le (e:=20) hs)
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at ht₁
  exact ht₁

theorem call (hk : k < 4*D.p) (hj : j < D.J) :
    D.fee + (unitRate W (rows k j) (D.strips j) * (D.n+1) +
      (hullCost W (2*D.n) + D.fee)) ≤ D.bandCost := by
  have hh := D.Tlarge
  have hx : W.size+2 ≤ D.T := by unfold T;omega
  have hu : 2^30 ≤ D.T^4 :=
    (by decide : 2^30 ≤ 1000^4).trans (Nat.pow_le_pow_left hh 4)
  have hc : 2^30*(W.size+2)^4 ≤ D.T^120 :=
    (times hu (Nat.pow_le_pow_left hx 4)).trans (up hh (by decide))
  have hg : hullCost W (2*D.n) ≤ D.T^120 * (2*(D.n+1)) :=
    Nat.mul_le_mul hc (by omega)
  rw [mul_left_comm _ 2] at hg
  have hf : 1024 ≤ D.T^120 :=
    (show 1024 ≤ 1000^2 by decide).trans ((Nat.pow_le_pow_left hh 2).trans (up hh (by decide)))
  have hb : 1000*D.T^120 ≤ D.T^180 := (absorb hh 120).trans (up hh (by decide))
  have := Nat.mul_le_mul_right (D.n+1) hb
  rw [mul_assoc] at this
  have := Nat.mul_le_mul_right (D.n+1) hf
  have := Nat.mul_le_mul_right (D.n+1) (D.unit hk hj)
  change 1024*(D.n+1) + (_ + (_ + 1024*(D.n+1))) ≤ D.T^180*(D.n+1)
  omega

theorem fees : D.fee ≤ D.bandCost ∧ sweepCost W D.n ≤ D.bandCost := by
  have hh := D.Tlarge
  have hf : 1024 ≤ D.T^180 :=
    (show 1024 ≤ 1000^2 by decide).trans ((Nat.pow_le_pow_left hh 2).trans (up hh (by decide)))
  have ht : 128*(W.size+2) ≤ D.T^180 := by
    have hu := absorb hh 1
    rw [pow_one] at hu
    apply le_trans _ (hu.trans (up hh (by decide)))
    unfold T
    omega
  unfold sweepCost
  rw [mul_right_comm]
  exact ⟨Nat.mul_le_mul_right _ hf,Nat.mul_le_mul_right _ ht⟩

theorem prod (_hu : 1000 ≤ u) (hx : x ≤ u^a*n) (hy : y ≤ u^b) :
    y*x ≤ u^(b+a)*n := by
  rw [pow_add,mul_assoc]
  exact Nat.mul_le_mul hy hx

theorem total : D.allCost ≤ rate D.q W * D.n := by
  have hh := D.Tlarge
  have hn := D.nonempty
  have hx : 2*D.p ≤ D.T^2 := by
    have hm := absorb hh 1
    rw [pow_one,show 1+1 = (2:ℕ) from rfl] at hm
    unfold p;unfold T at *;omega
  obtain ⟨hf,hs⟩ := D.fees
  have ha : 1 ≤ D.fee := by unfold fee;omega
  have hb : D.bandCost ≤ 2*(D.T^180*D.n) := by
    change D.T^180*(D.n+1) ≤ _
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc : D.columnCost+1 ≤ D.T^182*D.n := by
    have hu : D.J * (D.bandCost + 1) ≤ D.T * (4*(D.T^180*D.n)) :=
      Nat.mul_le_mul D.Jle (by omega)
    rw [mul_left_comm _ 4,← mul_assoc D.T,← pow_succ',show 180+1 = (181:ℕ) from rfl] at hu
    have hd := Nat.mul_le_mul_right D.n (up hh (by decide : 180 ≤ 181))
    have ht : 1000 * (D.T^181 * D.n) ≤ D.T^182 * D.n := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (absorb hh 181)
    unfold columnCost
    omega
  have hu := prod hh hc hx
  rw [show 2+182 = (184:ℕ) from rfl] at hu
  have hd := Nat.mul_le_mul_right D.n (up hh (by decide : 180 ≤ 184))
  have ht : 1000 * (D.T^184 * D.n) ≤ D.T^256 * D.n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((absorb hh 184).trans (up hh (by decide)))
  change D.fee + (2*D.p * (D.columnCost+1)+1) + (D.fee + sweepCost W D.n + D.fee) ≤ D.T^256 * D.n
  omega

end DSA.RAM.UnitHeap.Multi.Data
