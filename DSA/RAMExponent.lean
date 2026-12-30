/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRounding
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

namespace DSA.RAM.Round

open Near Box.Algorithm

def signedLevel (a b : ℕ) : ℤ :=
  if b ≤ a then ((a/b).size:ℤ)-1 else -((b/a).size:ℤ)

theorem size_log {a : ℕ} (h : 0 < a) : a.size = a.log2+1 := by
  apply le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
  exact Nat.lt_size.mpr (Nat.log2_self_le h.ne')

theorem signedLevel_eq {x : ℚ} (h : 0 < x) (n d : ℕ) :
    signedLevel x.num.natAbs x.den - precision n d = exponent x n d := by
  obtain ⟨hn,ha⟩ := repr_pos h
  have he := Rat.num_div_den x
  rw [ha,Int.cast_natCast] at he
  have hb : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have h₁ : 1 ≤ x ↔ x.den ≤ x.num.natAbs := by
    conv => lhs; rhs; rw [← he]
    rw [one_le_div hb]
    norm_cast
  rw [exponent,signedLevel]
  by_cases h' : x.den ≤ x.num.natAbs
  · rw [ite_eq_left h',ite_eq_left (h₁.mpr h'),level,div_one]
    conv_rhs => rw [← he]
    rw [Nat.floor_div_eq_div,
      size_log (Nat.div_pos h' x.den_pos)]
    omega
  · have hx : 0 < x.num.natAbs := by omega
    rw [ite_eq_right h',ite_eq_right (mt h₁.mp h'),level]
    conv_rhs => rw [← he,one_div_div]
    rw [Nat.floor_div_eq_div,size_log (Nat.div_pos (le_of_not_ge h') hx)]

theorem signedLevel_le (a b : ℕ) :
    (signedLevel a b).natAbs ≤ a.size + b.size + 1 := by
  have h₁ := Nat.size_le_size (Nat.div_le_self a b)
  have h₂ := Nat.size_le_size (Nat.div_le_self b a)
  unfold signedLevel
  split <;> omega

theorem exponent_le {x : ℚ} (h : 0 < x) (n d : ℕ) :
    (exponent x n d).natAbs ≤ bits x.num + bits x.den + precision n d := by
  rw [← signedLevel_eq h,width_den]
  have := signedLevel_le x.num.natAbs x.den
  unfold bits
  omega
where
  width_den : bits (x.den:ℤ) = x.den.size+1 := by simp [bits]

end DSA.RAM.Round
