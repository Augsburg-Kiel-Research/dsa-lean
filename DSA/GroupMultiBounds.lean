/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupMultiCall

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi.Data
open Box
variable {B W i j k n u x y a b : ℕ} (D : Data B W)


theorem bounds : Bounds D := by
  obtain ⟨hn,hp,hs,hj,hd⟩ := D.moderate
  have hw : 1000 ≤ W := D.Vlarge.trans D.Vle
  have hm := Nat.le_trans (Nat.div_le_self D.cap (D.q^16)) (D.cap_le.trans hs)
  have he : 2*W ≤ B := by
    have hu : W^2 ≤ B := (up hw (by decide : 2 ≤ 8)).trans D.width_upper
    rw [sq] at hu
    exact (Nat.mul_le_mul_right W (by omega : 2 ≤ W)).trans hu
  refine ⟨by omega,he,hn,hp,hs,hj,hd,?_,?_,fun _ hk h₁ h₂ => D.enough hk h₁ h₂,
    fun _ hk h₁ => D.call hk h₁,D.total⟩
  · have hl : 2*D.p*D.M ≤ W^2 := by rw [sq];exact Nat.mul_le_mul (by omega) hm
    have hr : D.n*D.maxDen + D.maxDen ≤ W^2 := by
      rw [← Nat.succ_mul,sq]
      have := D.nonempty
      exact Nat.mul_le_mul (by omega) hd
    exact (times hl hr).trans ((up hw (by decide)).trans D.width_upper)
  · apply le_trans _ ((up hw (by decide : 2 ≤ 8)).trans D.width_upper)
    rw [sq]
    exact Nat.mul_le_mul hs hd

end DSA.RAM.UnitHeap.Multi.Data
