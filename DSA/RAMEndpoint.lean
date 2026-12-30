/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMCompare

@[expose] public section

/-!
# Bit bound for the rational comparison program

The signed numerator and positive denominator can have different
lengths. The estimate uses the sum of the lengths of the two inputs.
-/
namespace DSA.RAM

def allowance (n : ℕ) := (8*n+60)*((2*n).log2+1)^2

theorem mul_price (x y : ℤ) {n : ℕ} (hn : bits x + bits y ≤ n) :
    price .mul x y ≤ 2*n*((2*n).log2+1)^2 := by
  let m := bits x + bits y + bits (x*y)
  have he : m ≤ 2*n := by unfold m; have := product x y; omega
  have hm : m ≠ 0 := by unfold m bits; omega
  have hl : m.log2 ≤ (2*n).log2 :=
    Nat.le_of_lt_succ ((Nat.log2_lt hm).mpr (he.trans_lt Nat.lt_log2_self))
  exact Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _)

theorem cost_bound (x a y b : ℤ) {n : ℕ} (h : bits x + bits a + bits y + bits b ≤ n) :
    compareCost x a y b ≤ allowance n := by
  let r := ((2*n).log2+1)^2
  have h₁ : price .mul x b ≤ 2*n*r := mul_price _ _ (by omega)
  have h₂ : price .mul y a ≤ 2*n*r := mul_price _ _ (by omega)
  have h₃ : 4*n+60 ≤ (4*n+60)*r :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have h₄ : allowance n = (4*n+60)*r + 2*n*r + 2*n*r := by
    change (8*n+60)*r = _
    rw [← Nat.add_mul,← Nat.add_mul]
    congr 1
    omega
  rw [h₄,compareCost]
  have := product x b
  have := product y a
  omega

def words (x y : ℚ) : Input := #[x.num,x.den,y.num,y.den]

theorem cross (x y : ℚ) :
    x.num * (y.den:ℤ) < y.num * (x.den:ℤ) ↔ x < y := by
  have he := div_lt_div_iff₀ (show (0:ℚ) < x.den by exact_mod_cast x.den_pos)
    (show (0:ℚ) < y.den by exact_mod_cast y.den_pos) (a := (x.num:ℚ)) (c := (y.num:ℚ))
  rw [Rat.num_div_den,Rat.num_div_den] at he
  exact_mod_cast he.symm

theorem compare_endpoint (x y : ℚ) :
    let s := runFor compareProgram (words x y) 13
    s.status = .halted ∧ result s = [if x < y then 1 else 0] ∧
      s.time ≤ allowance (inputLength (words x y)) := by
  obtain ⟨hs,ho,ht⟩ := compare_raw x.num x.den y.num y.den
  refine ⟨hs,by simpa only [cross,words] using ho,ht.trans (cost_bound _ _ _ _ ?_)⟩
  simp [inputLength,words,Nat.add_assoc]

end DSA.RAM
