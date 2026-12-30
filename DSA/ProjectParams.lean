/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSmall
public import DSA.Scale

@[expose] public section

namespace DSA.Project

/-! Parameters for the bounded-reuse search. The classification is
fixed before any comparison packing or time cuts are chosen. -/

structure Params where
  q : ℕ
  ε : ℚ
  hq : 0 < q
  he : 0 < ε
  one : ε ≤ 1

namespace Params
variable (p : Params)

def b := p.ε / (128 * ((p.q:ℚ)+1))
def r := ⌈(p.q:ℚ)/p.b⌉₊
def η := p.b * Box.rho p.b / 4
def U := 2 + ⌈1/p.η⌉₊
def G := ⌈4*(p.U:ℚ)/(p.b*p.η)⌉₊
def C := 4 * p.q * (2*p.r+1)
def J := ⌈4*(p.q:ℚ)*p.C^2/p.η⌉₊
def N := (2*p.G + 2*p.q*p.G*p.C^p.q) * (4*p.J)^p.q
def τ := p.b^2*p.η / (1000 * p.N^2)
def h := p.τ^40
def B := p.τ^18
def g := p.b*p.h

theorem q1 : 1 ≤ (p.q:ℚ) := by exact_mod_cast p.hq
theorem bp : 0 < p.b := div_pos p.he (by positivity)
theorem bl : p.b ≤ 1/128 := by
  rw [b,div_le_iff₀ (by positivity)]
  linarith [p.one,p.q1]
theorem b1 : p.b ≤ 1 := p.bl.trans (by norm_num)
theorem rp : 0 < p.r := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr p.hq) p.bp)
theorem rb : (p.q:ℚ) ≤ p.b*p.r := (div_le_iff₀' p.bp).mp (Nat.le_ceil _)
theorem ηp : 0 < p.η := div_pos (mul_pos p.bp (Box.rho_pos p.bp)) (by norm_num)
theorem ηρ : p.η ≤ Box.rho p.b := by
  rw [η]
  linarith [mul_le_of_le_one_left (Box.rho_pos p.bp).le p.b1,Box.rho_pos p.bp]
theorem ρb : Box.rho p.b ≤ p.b := by
  have hh : (1:ℚ) ≤ Box.order p.b := by
    exact_mod_cast (show 1 ≤ Box.order p.b from le_trans (by decide : 1 ≤ 32)
      (Box.order_ge p.bp p.b1))
  exact div_le_self p.bp.le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hh))
theorem ηb : p.η ≤ p.b := p.ηρ.trans p.ρb
theorem η1 : p.η ≤ 1 := p.ηb.trans p.b1
theorem Up : 0 < p.U := by unfold U; omega
theorem Gp : 0 < p.G :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (by decide) (Nat.cast_pos.mpr p.Up)) (mul_pos p.bp p.ηp))
theorem Cp : 0 < p.C :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.hq) (Nat.succ_pos _)
theorem Jp : 0 < p.J :=
  Nat.ceil_pos.mpr (div_pos (mul_pos (mul_pos (by decide) (Nat.cast_pos.mpr p.hq))
    (pow_pos (Nat.cast_pos.mpr p.Cp) _)) p.ηp)
theorem Np : 0 < p.N :=
  Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos (by decide) p.Gp) _)
    (Nat.pow_pos (Nat.mul_pos (by decide) p.Jp))
theorem N1 : 1 ≤ (p.N:ℚ) := by exact_mod_cast p.Np
theorem τp : 0 < p.τ := by
  have := p.Np
  exact div_pos (mul_pos (pow_pos p.bp _) p.ηp) (by positivity)
theorem τb : p.τ ≤ p.b^2*p.η/1000 :=
  div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) p.ηp.le) (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ p.N1))
theorem τsmall : p.τ ≤ 1/1000 := by
  apply p.τb.trans
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left p.ηp.le
    (pow_le_one₀ p.bp.le p.b1)).trans p.η1) (by norm_num)
theorem τ1 : p.τ ≤ 1 := p.τsmall.trans (by norm_num)
theorem τη : p.τ ≤ p.η := by
  apply p.τb.trans
  exact (div_le_self (mul_nonneg (sq_nonneg _) p.ηp.le) (by norm_num)).trans
    (mul_le_of_le_one_left p.ηp.le (pow_le_one₀ p.bp.le p.b1))
theorem hp : 0 < p.h := pow_pos p.τp _
theorem Bp : 0 < p.B := pow_pos p.τp _
theorem gp : 0 < p.g := mul_pos p.bp p.hp
theorem hB : p.h ≤ p.B := pow_le_pow_of_le_one p.τp.le p.τ1 (by decide : 18 ≤ 40)
theorem Bτ : p.B ≤ p.τ := pow_le_of_le_one p.τp.le p.τ1 (by decide : 18 ≠ 0)
theorem hη : p.h ≤ p.η := p.hB.trans (p.Bτ.trans p.τη)

end Params

end DSA.Project
