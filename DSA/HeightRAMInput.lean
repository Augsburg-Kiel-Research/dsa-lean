/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLevelCost
public import DSA.RAMIteration
public import DSA.TrialCount

@[expose] public section

/-!
# Height stream on the bit-cost RAM

The first pair is the numerator and denominator of the accuracy.
Consecutive pairs thereafter are positive input heights. No endpoint,
count, bit length or exponent is supplied separately.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

def input (X : Instance (Fin n)) (ε : ℚ) : Input :=
  Array.ofFn fun i : Fin (2*n+2) =>
    let x := if h : i.val < 2 then ε else
      X.height ⟨i.val / 2 - 1, by
        have lo : 1 ≤ i.val / 2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
          (by simpa only [Nat.one_mul] using Nat.le_of_not_gt h)
        apply (Nat.sub_lt_iff_lt_add lo).2
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n]
        exact i.isLt⟩
    if i.val % 2 = 0 then x.num else (x.den:ℤ)

theorem count (X : Instance (Fin n)) (ε : ℚ) : (input X ε).size = 2*n+2 := by
  simp [input]

theorem num (X : Instance (Fin n)) (ε : ℚ) :
    (input X ε)[0]'(by rw [count]; omega) = ε.num := by simp [input]

theorem den (X : Instance (Fin n)) (ε : ℚ) :
    (input X ε)[1]'(by rw [count]; omega) = (ε.den:ℤ) := by simp [input]

theorem read_num (X : Instance (Fin n)) (ε : ℚ) (i : Fin n) :
    (input X ε)[2*i.val+2]'(by rw [count]; omega) = (X.height i).num := by
  simp only [input,Array.getElem_ofFn]
  rw [dite_eq_right (by omega : ¬2*i.val+2 < 2),ite_eq_left (by omega : (2*i.val+2)%2 = 0)]
  congr 2
  exact Fin.ext (by dsimp; omega)

theorem read_den (X : Instance (Fin n)) (ε : ℚ) (i : Fin n) :
    (input X ε)[2*i.val+3]'(by rw [count]; omega) = ((X.height i).den:ℤ) := by
  simp only [input,Array.getElem_ofFn]
  rw [dite_eq_right (by omega : ¬2*i.val+3 < 2),ite_eq_right (by omega : ¬(2*i.val+3)%2 = 0)]
  congr 3
  exact Fin.ext (by dsimp; omega)

def cost (x : ℚ) := bits x.num + bits x.den

theorem pair_sum (X : Instance (Fin n)) (ε : ℚ) :
    inputLength (input X ε) = cost ε + Round.volume X := by
  let f (i : ℕ) := bits ((input X ε)[i]?.getD 0)
  have he : inputLength (input X ε) = ∑ i ∈ range (2*n+2), f i := by
    rw [← count X ε,inputLength,← Fin.sum_univ_eq_sum_range,← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [f]
  have aux (k : ℕ) (hk : k ≤ n) : ∑ i ∈ range (2*k+2), f i =
      cost ε + ∑ i ∈ range k, (if h : i < n then Round.length X ⟨i,h⟩ else 0) := by
    induction k with
    | zero =>
      have h₀ : 0 < (input X ε).size := by rw [count];omega
      have h₁ : 1 < (input X ε).size := by rw [count];omega
      simp [cost,f,sum_range_succ,Array.getElem?_eq_getElem h₀,Array.getElem?_eq_getElem h₁,num,den]
    | succ k ih =>
      have h₀ : 2*k+2 < (input X ε).size := by rw [count];omega
      have h₁ : 2*k+3 < (input X ε).size := by rw [count];omega
      have hh : k < n := hk
      have hnum := read_num X ε ⟨k,hh⟩
      have hden := read_den X ε ⟨k,hh⟩
      rw [show 2*(k+1)+2 = 2*k+2+1+1 by omega, sum_range_succ,sum_range_succ,
        ih (by omega),sum_range_succ,dite_eq_left hh]
      simp only [f,Array.getElem?_eq_getElem h₀,Array.getElem?_eq_getElem h₁,Option.getD_some,
        hnum,hden,Round.length]
      omega
  rw [he,aux n le_rfl,← Fin.sum_univ_eq_sum_range]
  simp [Round.volume]

theorem words_le (I : Input) : I.size ≤ inputLength I := by
  suffices ∀ l : List ℤ, l.length ≤ (l.map bits).sum by simpa [inputLength] using this I.toList
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; unfold bits at *; omega

def d (ε : ℚ) := Rounding.accuracy ε

theorem dp (h : 0 < ε) : 0 < d ε := Nat.ceil_pos.mpr (one_div_pos.mpr h)

theorem accuracy (h : 0 < ε) : Round.quotient ε.den ε.num.natAbs 0 = d ε := by
  obtain ⟨hp,he⟩ := Round.repr_pos h
  have hh := Rat.num_div_den ε
  rw [he,Int.cast_natCast] at hh
  rw [Round.value ε.den_pos (by omega : 0 < ε.num.natAbs),zpow_zero,div_one]
  show _ = ⌈1/ε⌉₊
  conv_rhs => rw [← hh,one_div_div]

theorem d_le (h : 0 < ε) : d ε ≤ ε.den := by
  rw [← accuracy h,Round.quotient]
  split
  · exact ε.den_pos
  · simp [Round.top,Round.bot]
    have := Nat.div_le_self (ε.den-1) ε.num.natAbs
    have := ε.den_pos
    omega

end DSA.RAM.Height
