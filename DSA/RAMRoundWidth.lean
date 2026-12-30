/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRounding

@[expose] public section

namespace DSA.RAM.Round

theorem width_nat (a : ℕ) : bits (a:ℤ) = a.size+1 := by simp [bits]

theorem width_size (a : ℤ) : bits (a.natAbs.size:ℤ) ≤ bits a := by
  have hh : a.natAbs.size.size ≤ a.natAbs.size :=
    Nat.size_le.mpr (Nat.lt_two_pow_self)
  rw [width_nat,bits]
  exact Nat.succ_le_succ hh

theorem width_bot {a b : ℕ} {e : ℤ} (h : e < (a.size:ℤ)) (hb : 0 < b) :
    bits (bot b e:ℤ) ≤ bits (b:ℤ) + bits (a:ℤ) := by
  rw [width_nat,width_nat,width_nat,bot,← Nat.shiftLeft_eq,Nat.size_shiftLeft hb.ne']
  omega

theorem width_top {a b : ℕ} {e : ℤ} (ha : 0 < a) (hb : 0 < b) :
    bits (top a e:ℤ) ≤ bits (quotient a b e:ℤ) + bits (bot b e:ℤ) := by
  have he := (quotient_le ha hb (k := quotient a b e) (e := e)).mp le_rfl
  have hi := product (quotient a b e:ℤ) (bot b e:ℤ)
  rw [← Nat.cast_mul,width_nat] at hi
  rw [width_nat]
  exact (Nat.succ_le_succ (Nat.size_le_size he)).trans hi

theorem full_values {a b : ℕ} {e : ℤ} (h : e < (a.size:ℤ)) (ha : 0 < a) :
    (a:ℤ) * 2 ^ (-e).toNat = (top a e:ℤ) ∧ (b:ℤ) * 2 ^ e.toNat = (bot b e:ℤ) ∧
    (top a e:ℤ) - 1 = ((top a e - 1:ℕ):ℤ) ∧
    ((top a e - 1:ℕ):ℤ) / (bot b e:ℤ) = (((top a e-1)/bot b e:ℕ):ℤ) ∧
    (((top a e - 1)/bot b e:ℕ):ℤ) + 1 = (quotient a b e:ℤ) := by
  refine ⟨by simp [top],by simp [bot],?_,?_,?_⟩
  · rw [Nat.cast_sub (top_pos ha e),Nat.cast_one]
  · exact (Int.natCast_ediv _ _).symm
  · rw [quotient,ite_eq_right h.not_ge,Nat.cast_add,Nat.cast_one]

end DSA.RAM.Round
