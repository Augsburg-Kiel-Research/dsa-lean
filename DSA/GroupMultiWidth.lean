/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiBounds
public import DSA.RAMSortRun

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Data
open Box
variable {B W i j k n u x y a b : ℕ} (D : Data B W)


def V := D.s+D.n+D.q+2
def T := D.q+W.size+2

theorem Vlarge : 1000 ≤ D.V := by unfold V;have := D.large;omega
theorem Tlarge : 1000 ≤ D.T := by unfold T;have := D.large;omega
theorem Vle : D.V ≤ W :=
  (Nat.le_self_pow (by decide : 256 ≠ 0) _).trans D.width_lower

theorem up (hu : 1000 ≤ u) (hab : a ≤ b) : u^a ≤ u^b :=
  Nat.pow_le_pow_right (by omega) hab

theorem times (hx : x ≤ u^a) (hy : y ≤ u^b) : x*y ≤ u^(a+b) := by
  rw [pow_add];exact Nat.mul_le_mul hx hy

theorem absorb (hu : 1000 ≤ u) (a : ℕ) : 1000*u^a ≤ u^(a+1) := by
  rw [pow_succ'];exact Nat.mul_le_mul_right _ hu

theorem params (hq : D.q ≤ u) (hj : j+1 ≤ u) (hk : k < 4*D.p) :
    rows k j ≤ u^2 ∧ D.strips j ≤ u^4 := by
  have hh : 1000 ≤ u := D.large.trans hq
  have hm : 4*D.p ≤ u^2 := by
    have := absorb hh 1
    rw [pow_one,show 1+1 = (2:ℕ) from rfl] at this
    unfold p;omega
  constructor
  · have := D.pbig
    cases j <;> simp only [rows] <;> omega
  · exact times (by omega : D.p ≤ u^2) (Nat.pow_le_pow_left hj 2)

theorem basic (hu : 1000 ≤ u) (hy : y ≤ u^10) : budget y ≤ u^21 := by
  have hh := Nat.log2_le_self y
  have hv : u ≤ u^10 := Nat.le_self_pow (by decide) _
  have hl : levels y ≤ 3*u^10 := by unfold levels;omega
  calc
    _ ≤ 2*u^10*(3*u^10) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hy) hl
    _ = 6*u^20 := by ring
    _ ≤ 1000*u^20 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := absorb hu 20

theorem allocations (hu : 1000 ≤ u) (hn : n ≤ u) (hy : x*y*y ≤ u^10) :
    10+10*n+Fast.rowCount x y n+x*y*y ≤ u^256 := by
  have hb := basic hu hy
  have hv : u ≤ u^21 := Nat.le_self_pow (by decide) _
  have hm : 1+4*budget (x*y*y) ≤ u^22 := by have := absorb hu 21;rw [show 21+1 = (22:ℕ) from rfl] at this;omega
  have hc : Fast.capacity (budget (x*y*y)) ≤ u^43 := times hm hb
  have hs : n.size ≤ u^1 := by rw [pow_one];exact (Nat.size_le_self _).trans hn
  have hw : Fast.width x y n ≤ u^44 := times hs hc
  have := up hu (by decide : 21 ≤ 44)
  have := up hu (by decide : 10 ≤ 44)
  apply le_trans _ (up hu (by decide : 45 ≤ 256))
  apply le_trans _ (absorb hu 44)
  unfold Fast.rowCount
  omega

theorem enough (hk : k < 4*D.p) (hj : j < D.J) (hn : n ≤ D.n) :
    10+10*n+Fast.rowCount (rows k j) (D.strips j) n+
      rows k j * D.strips j * D.strips j ≤ W := by
  have hl := Nat.size_le_self D.s
  unfold J at hj
  obtain ⟨hb,hs⟩ := D.params (by unfold V;omega : D.q ≤ D.V) (by unfold V;omega : j+1 ≤ D.V) hk
  exact (allocations D.Vlarge (by unfold V;omega : n ≤ D.V) (times (times hb hs) hs)).trans
    D.width_lower

theorem moderate : 2*D.n ≤ W ∧ 4*D.p ≤ W ∧ D.s ≤ W ∧ 2^D.J ≤ W ∧ D.maxDen ≤ W := by
  have hh := D.Vlarge
  have hx : 4*D.p ≤ D.V^2 := by
    have := absorb hh 1;rw [pow_one,show 1+1 = (2:ℕ) from rfl] at this
    unfold p;unfold V at *;omega
  have hy : 2^D.J ≤ D.V^2 := by
    have := absorb hh 1;rw [pow_one,show 1+1 = (2:ℕ) from rfl] at this
    have hv := Sorting.pad_le D.s
    unfold Sorting.padded at hv
    unfold J; unfold V at *;omega
  have hm : 2*D.n ≤ D.V^2 := by
    have := absorb hh 1;rw [pow_one,show 1+1 = (2:ℕ) from rfl] at this
    unfold V at *;omega
  have hw : D.V^2 ≤ W := (up hh (by decide : 2 ≤ 256)).trans D.width_lower
  exact ⟨hm.trans hw,hx.trans hw,(by have := D.Vle;unfold V at this;omega),hy.trans hw,
    (times hx hy).trans ((up hh (by decide : 4 ≤ 256)).trans D.width_lower)⟩

end DSA.RAM.UnitHeap.Multi.Data
