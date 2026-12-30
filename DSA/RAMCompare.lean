/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMCost
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Comparing two rational records

Four input words encode signed numerators and positive denominators.
Only two cross products are needed. The program writes one if the first
record precedes the second and zero otherwise.
-/
namespace DSA.RAM

def inputLength (I : Input) := (I.toList.map bits).sum

def compareProgram : Program := ⟨5,#[
  .inputWord 1 0, .intConst 0 1, .inputWord 2 0, .intConst 0 2,
  .inputWord 3 0, .intConst 0 3, .inputWord 4 0,
  .intBinary .mul 1 1 4, .intBinary .mul 3 3 2,
  .branchInt .less 1 3 10 13,
  .intConst 0 1, .emit 0, .halt,
  .intConst 0 0, .emit 0, .halt]⟩

def compareCost (x a y b : ℤ) :=
  2*(bits x+bits a+bits y+bits b) + price .mul x b + price .mul y a +
    bits (x*b) + bits (y*a) + 60

theorem compare_raw (x a y b : ℤ) :
    let s := runFor compareProgram #[x,a,y,b] 13
    s.status = .halted ∧ result s = [if x*b < y*a then 1 else 0] ∧ s.time ≤ compareCost x a y b := by
  have b0 : bits 0 = 1 := rfl
  have b1 : bits 1 = 2 := rfl
  have b2 : bits 2 = 3 := rfl
  have b3 : bits 3 = 3 := rfl
  have b10 : bits 10 = 5 := rfl
  have b13 : bits 13 = 5 := rfl
  by_cases h : x*b < y*a <;>
    simp [compareProgram,runFor,initialState,run,step,execute,charge,setInt,result,
      instructionCost,payload,compareInt,evaluateInt,h,compareCost,Function.update] <;> omega

theorem product (x y : ℤ) : bits (x*y) ≤ bits x + bits y := by
  have hx : x.natAbs < 2 ^ x.natAbs.size := Nat.size_le.mp le_rfl
  have hy : y.natAbs < 2 ^ y.natAbs.size := Nat.size_le.mp le_rfl
  have hh : (x*y).natAbs.size ≤ x.natAbs.size+y.natAbs.size := by
    rw [Nat.size_le,Int.natAbs_mul,pow_add]
    exact (Nat.mul_le_mul_right _ hx.le).trans_lt (Nat.mul_lt_mul_of_pos_left hy
      (Nat.pow_pos (by decide)))
  unfold bits
  omega

end DSA.RAM
