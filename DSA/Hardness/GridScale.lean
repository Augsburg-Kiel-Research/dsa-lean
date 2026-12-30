/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridMiddleSpec
public import DSA.Hardness.GridTime
public import DSA.Hardness.Loss

@[expose] public section

/-!
## Parameters of the two logarithmic grid constructions

Both grids take as many division rounds as half the side of the
array. Each parent supplies exactly half of one more than a power
of three in red terminals. We retain this factor in the loss count.
-/

namespace DSA.Hardness.Grid

structure Scale (m d L : ℕ) : Prop where
  low : 2 ≤ d
  rows : m = 2*d^2*((3^d+1)/2)
  bits : L = Nat.clog 2 m

namespace Scale

variable {m d L K : ℕ} (s : Scale m d L)

theorem twice (d : ℕ) : 2*((3^d+1)/2) = 3^d+1 := by
  have h : 3^d % 2 = 1 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [pow_succ]; omega
  omega

include s

theorem pos : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) s.low

theorem rows_eq : m = d^2*(3^d+1) := by
  rw [s.rows,Nat.mul_comm 2,Nat.mul_assoc,twice]

theorem rooms_eq : m = rooms (Block d) d := by
  rw [rooms,block_card,s.rows]

theorem size : 40 ≤ m := by
  rw [s.rows_eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left s.low 2)
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 3) s.low) 1)

theorem rows_pos : 0 < m := by have := s.size; omega

theorem width : m ≤ 2^L := by rw [s.bits]; exact Nat.le_pow_clog (by decide) _

theorem levels : 3*d ≤ 2*L := by
  have h : 3^d ≤ m := by
    rw [s.rows_eq]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos s.pos))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2^(3*d) = 8^d := by rw [pow_mul]; norm_num
    _ ≤ 9^d := Nat.pow_le_pow_left (by decide) _
    _ = (3^d)^2 := by rw [← pow_mul,Nat.mul_comm, pow_mul]; norm_num
    _ ≤ (2^L)^2 := Nat.pow_le_pow_left (h.trans s.width) _
    _ = 2^(2*L) := by rw [← pow_mul,Nat.mul_comm]

theorem bits_ge : 6 ≤ L := by
  have le : 2^5 < 2^L := lt_of_lt_of_le (by decide : 2^5 < 40) (s.size.trans s.width)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp le

theorem bits_pos : 0 < L := by have := s.bits_ge; omega

theorem bits_le : L ≤ 4*d := by
  rw [s.bits]
  apply Nat.clog_le_of_le_pow
  have h : 3^d+1 ≤ 4^d := Nat.pow_lt_pow_left (by decide) s.pos.ne'
  calc
    m = d^2*(3^d+1) := s.rows_eq
    _ ≤ (2^d)^2 * 4^d := Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) h
    _ = 2^(4*d) := by
      rw [← pow_mul,Nat.mul_comm d 2,show 4^d = 2^(2*d) by rw [pow_mul]; norm_num,
        ← pow_add,show 2*d+2*d = 4*d by omega]

theorem small_peak : 168*m ≤ 4*(2*d^2)*(42*3^d) ∧ 4*(2*d^2)*(42*3^d) ≤ 336*m := by
  rw [s.rows_eq,show 4*(2*d^2)*(42*3^d) = 336*(d^2*3^d) by ring,mul_add,mul_one]
  have := Nat.le_mul_of_pos_right (d^2) (by positivity : 0 < 3^d)
  omega

theorem large_peak : 1680*m*L ≤ 4*(2*d^2)*(420*L*3^d) ∧
    4*(2*d^2)*(420*L*3^d) ≤ 3360*m*L := by
  have lo := Nat.mul_le_mul_right (10*L) s.small_peak.1
  have hi := Nat.mul_le_mul_right (10*L) s.small_peak.2
  rw [show 4*(2*d^2)*(420*L*3^d) = 4*(2*d^2)*(42*3^d)*(10*L) by ring]
  exact ⟨le_trans (by apply le_of_eq; ring) lo,hi.trans_eq (by ring)⟩

theorem log_lower (hk : 2*m ≤ K) : (L : ℝ) ≤ Real.log K / Real.log 2 := by
  have ub : 2^L < 2*m := by
    rw [s.bits]
    have hm := s.size
    simpa using (exponent_bounds (S := m) (by omega) (by decide : 0 < 1)).2.2.2
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (by norm_num) _) (by exact_mod_cast ub.le.trans hk)

theorem log_bounds (lo : 2*m ≤ K) (hi : K ≤ 3360*m*L) :
    L ≤ Nat.clog 2 K ∧ Nat.clog 2 K ≤ 4*L := by
  constructor
  · rw [s.bits]
    exact Nat.clog_mono_right 2 (by omega)
  · apply Nat.clog_le_of_le_pow
    calc
      K ≤ 3360*m*L := hi
      _ ≤ 2^12*2^L*2^L := Nat.mul_le_mul (Nat.mul_le_mul (by decide) s.width)
        Nat.lt_two_pow_self.le
      _ = 2^(12+L+L) := by rw [pow_add,pow_add]
      _ ≤ 2^(4*L) := Nat.pow_le_pow_right (by decide) (by have := s.bits_ge; omega)

theorem maximum_bounds {a : ℕ} (peak : K = 4*(2*d^2)*a) (lo : 2*m ≤ K)
    (hi : K ≤ 3360*m*L) :
    K ≤ 4*a*(Nat.clog 2 K)^2 ∧ 4*a*(Nat.clog 2 K)^2 ≤ 128*K := by
  obtain ⟨hl,hu⟩ := s.log_bounds lo hi
  have := s.levels
  have := s.bits_le
  have h₁ : 2*d^2 ≤ (Nat.clog 2 K)^2 := by
    have le : (3*d)^2 ≤ (2*Nat.clog 2 K)^2 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow,mul_pow] at le
    omega
  have h₂ : (Nat.clog 2 K)^2 ≤ 256*d^2 :=
    (Nat.pow_le_pow_left (by omega : Nat.clog 2 K ≤ 16*d) 2).trans_eq (by rw [mul_pow]; norm_num)
  exact ⟨le_trans (by rw [peak]; exact le_of_eq (by ring)) (Nat.mul_le_mul_left (4*a) h₁),
    (Nat.mul_le_mul_left (4*a) h₂).trans_eq (by rw [peak]; ring)⟩

end Scale
end DSA.Hardness.Grid
