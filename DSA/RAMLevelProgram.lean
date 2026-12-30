/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMHeightCost

@[expose] public section

namespace DSA.RAM.Round

/-- On a positive rational a/b, take the bit length of the
integer quotient of the larger of a,b by the smaller. In the
reciprocal case, exact powers are rounded to the previous power. -/
def levelProgram : Program := ⟨5,#[
  .inputWord 1 0, .intConst 3 1, .inputWord 2 3,
  .branchInt .less 1 2 9 4,
  .intBinary .div 4 1 2, .bitLength 4 4, .intBinary .sub 4 4 3, .emit 4, .halt,
  .intBinary .div 4 2 1, .bitLength 4 4, .intBinary .sub 4 0 4, .emit 4, .halt]⟩

def levelBase (a b : ℕ) :=
  let v := a / b
  50 + 3*bits a + 3*bits b + price .div a b + bits v + 5*bits v.size

theorem low {a b : ℕ} (ha : 0 < a) (h : a < b) :
    let s := runFor levelProgram #[a,b] 9
    s.status = .halted ∧ result s = [signedLevel a b] ∧ s.time ≤ levelBase b a := by
  have b0 : bits 0 = 1 := rfl
  have b1 : bits 1 = 2 := rfl
  have b9 : bits 9 = 5 := rfl
  have b4 : bits 4 = 4 := rfl
  have hs : bits (-((b/a).size:ℤ)) = bits (b/a).size := by simp [bits]
  have hp (x y : ℤ) : price .sub x y = bits x + bits y + bits (x-y) := rfl
  simp [levelProgram,runFor,initialState,run,step,execute,charge,setInt,result,
    instructionCost,payload,compareInt,evaluateInt,Function.update,ha.ne',h,h.not_ge,
    levelBase,signedLevel,hp,← Int.natCast_ediv,hs]
  omega

theorem high {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    let s := runFor levelProgram #[a,b] 9
    s.status = .halted ∧ result s = [signedLevel a b] ∧ s.time ≤ levelBase a b := by
  have b0 : bits 0 = 1 := rfl
  have b1 : bits 1 = 2 := rfl
  have b9 : bits 9 = 5 := rfl
  have b4 : bits 4 = 4 := rfl
  have hh : bits (((a/b).size:ℤ) - 1) ≤ bits (a/b).size := by
    have hh := Nat.size_pos.mpr (Nat.div_pos h hb)
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_sub hh,width_nat,width_nat]
    exact Nat.succ_le_succ (Nat.size_le_size (Nat.sub_le _ _))
  have hp (x y : ℤ) : price .sub x y = bits x + bits y + bits (x-y) := rfl
  simp [levelProgram,runFor,initialState,run,step,execute,charge,setInt,result,
    instructionCost,payload,compareInt,evaluateInt,Function.update,hb.ne',h,h.not_gt,
    levelBase,signedLevel,hp,← Int.natCast_ediv]
  omega

end DSA.RAM.Round
