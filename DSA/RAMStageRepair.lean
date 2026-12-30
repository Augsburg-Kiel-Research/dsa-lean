/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMStage

@[expose] public section

namespace DSA.RAM.Network
variable {α : Type} {v : α → ℚ} {x y z : ℕ → α} {b d k m : ℕ}

variable {n h r : ℕ}

theorem Left.stop_mod (hd : 0 < d) (hi : Left h d k) :
    (k+d)%(2*h) = k%(2*h)+d := by
  rw [← Nat.mod_add_mod k (2*h) d,Nat.mod_eq_of_lt (hi.inside hd)]

theorem Left.second_mod (hd : 0 < d) (hh : d ≠ h) (hi : Left h d k) :
    (k+d)%(2*d) < d := by
  rw [Left,ite_eq_right hh] at hi
  rw [mod_lower hd hi.1]
  have := Nat.mod_lt k (show 0 < 2*d by omega)
  omega

theorem inner_mod (hd : 0 < d) (hb : 2*d ∣ b) (hr : r < d) (j : ℕ) :
    (b+r+d+j*(2*d))%(2*d) = r+d := by
  rw [Nat.add_mul_mod_self_right,add_assoc]
  exact mod_offset _ _ (by omega) (by omega) hb

theorem Stage.repair (hs : Stage v n h d x y) (hd : 0 < d) (hm : 1 < m)
    (hh : h = m*d) (hb : 2*h ∣ b) (hn : b+2*h ≤ n) (hr : r < d) :
    Repair v (b+r) d m x y := by
  have hh' : d < h := by rw [hh]; simpa using Nat.mul_lt_mul_of_pos_right hm hd
  have hb' : 2*d ∣ b := dvd_trans ⟨m,by rw [hh];ring⟩ hb
  have hl (j : ℕ) (hj : j ≤ m-1) : j*(2*d)+2*d ≤ 2*h := by
    have := Nat.mul_le_mul_right (2*d) (show j+1 ≤ m by omega)
    rw [add_mul,one_mul] at this
    exact this.trans_eq (by rw [hh];ring)
  have he (j : ℕ) (hj : j ≤ m-1) :
      (b+r+d+j*(2*d))%(2*h) = r+d+j*(2*d) := by
    have := hl j hj
    rw [add_assoc b r,add_assoc b (r+d)]
    exact mod_offset _ _ (by omega) (by omega) hb
  constructor
  · apply hs.2 _ (by omega)
    · rw [Left,ite_eq_right hh'.ne,mod_offset _ _ (by omega) (by omega) hb']
      omega
    · intro j hj hj'
      have ht := hj'.stop_mod hd
      rw [hj,mod_offset _ _ (by omega) (by omega) hb] at ht
      omega
  · intro j hj
    have hhj := he j hj.le
    have hu : j*(2*d)+2*d+2*d ≤ 2*h := by
      have := hl (j+1) hj
      rwa [Nat.succ_mul] at this
    have hg : Left h d (b+r+d+j*(2*d)) := by
      rw [Left,ite_eq_right hh'.ne,inner_mod hd hb' hr,hhj]
      omega
    simpa [hh'.ne] using hs.1 _ (by omega) hg
  · have hm' : (m-1)*(2*d)+2*d = 2*h := by
      rw [← Nat.succ_mul,show (m-1).succ=m by omega,hh]
      ring
    apply hs.2 _ (by omega)
    · intro hf
      have ht := hf.inside hd
      rw [he _ le_rfl] at ht
      omega
    · intro j hj hj'
      have ht := hj'.second_mod hd hh'.ne
      rw [hj,inner_mod hd hb' hr] at ht
      omega

end DSA.RAM.Network
