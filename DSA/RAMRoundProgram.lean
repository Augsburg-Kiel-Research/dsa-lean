/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRounding

@[expose] public section

namespace DSA.RAM.Round

/-- Registers one and two hold the numerator and denominator,
register three the signed exponent. Register four holds one or the
final result. The branch at instruction six bypasses both shifts
when the numerator is already shorter than the unit. -/
def program : Program := ⟨6,#[
  .inputWord 1 0, .intConst 4 1, .inputWord 2 4, .intConst 5 2, .inputWord 3 5,
  .bitLength 5 1, .branchInt .less 3 5 7 13,
  .intBinary .shl 2 2 3, .intBinary .sub 3 0 3, .intBinary .shl 1 1 3,
  .intBinary .sub 1 1 4, .intBinary .div 1 1 2, .intBinary .add 4 1 4,
  .emit 4, .halt]⟩

def overhead (a b e : ℤ) := 60 + 3*bits a + 2*bits b + 3*bits e + 2*bits (a.natAbs.size:ℤ)

def extra (a b e : ℤ) :=
  let u := a * 2 ^ (-e).toNat
  let v := b * 2 ^ e.toNat
  let w := (u-1)/v
  price .shl b e + price .sub 0 e + price .shl a (-e) + price .sub u 1 +
    price .div (u-1) v + price .add w 1 + 2*bits (w+1)

theorem shortcut (a b e : ℤ) (h : (a.natAbs.size:ℤ) ≤ e) :
    let s := runFor program #[a,b,e] 15
    s.status = .halted ∧ result s = [1] ∧ s.time ≤ overhead a b e := by
  have b0 : bits 0 = 1 := rfl
  have b1 : bits 1 = 2 := rfl
  have b2 : bits 2 = 3 := rfl
  have b7 : bits 7 = 4 := rfl
  have b13 : bits 13 = 5 := rfl
  simp [program,runFor,initialState,run,step,execute,charge,setInt,result,
    instructionCost,payload,compareInt,not_lt.mpr h,overhead,Function.update]
  omega

set_option maxHeartbeats 600000 in
theorem full (a b e : ℤ) (h : e < (a.natAbs.size:ℤ)) (hb : b ≠ 0) :
    let s := runFor program #[a,b,e] 15
    s.status = .halted ∧ result s = [(a * 2 ^ (-e).toNat - 1) / (b * 2 ^ e.toNat) + 1] ∧
      s.time ≤ overhead a b e + extra a b e := by
  have b0 : bits 0 = 1 := rfl
  have b1 : bits 1 = 2 := rfl
  have b2 : bits 2 = 3 := rfl
  have b7 : bits 7 = 4 := rfl
  have b13 : bits 13 = 5 := rfl
  simp [program,runFor,initialState,run,step,execute,charge,setInt,result,
    instructionCost,payload,compareInt,evaluateInt,h,hb,overhead,extra,Function.update]
  omega

end DSA.RAM.Round
