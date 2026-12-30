/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMBill

@[expose] public section

/-!
# Inlined division by a signed power of two

Registers 4 and 5 hold a positive numerator and denominator, register
7 the common exponent. Register 6 receives the rounded height. The
first use of the same block divides the denominator of the accuracy
by its numerator with exponent zero.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

abbrev State := Frame 11
abbrev Code := Block 11
variable {I : Input} {s : State} {a b : ℕ} {e : ℤ}

structure Result (s t : State) (z : ℤ) : Prop where
  value : t.reg 6 = z
  reg : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → t.reg r = s.reg r
  out : t.out = s.out

structure Args (s : State) (a b : ℕ) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  num : s.reg 4 = a
  den : s.reg 5 = b

def divide : Code :=
  .atom (.intBinary .shl 5 5 7) ▷ .atom (.intBinary .sub 6 0 7) ▷
  .atom (.intBinary .shl 4 4 6) ▷ .atom (.intBinary .sub 4 4 1) ▷
  .atom (.intBinary .div 4 4 5) ▷ .atom (.intBinary .add 6 4 1)

def small : Test 11 := ⟨.less,7,6⟩
def rounded : Code := .atom (.bitLength 6 4) ▷ .cond small divide (.atom (.intMove 6 1))

theorem divide_spec (hs : Args s a b) (he : s.reg 7 = e)
    (ha : 0 < a) (hb : 0 < b) (h : e < (a.size:ℤ)) :
    ∃ t, Exec I divide s t (Round.extra a b e+6) ∧ Result s t (Round.quotient a b e) := by
  let v := (b:ℤ) * 2^e.toNat
  let u := (a:ℤ) * 2^(-e).toNat
  let w := (u-1)/v
  let s₁ := s.put 5 v
  let s₂ := s₁.put 6 (-e)
  let s₃ := s₂.put 4 u
  let s₄ := s₃.put 4 (u-1)
  let s₅ := s₄.put 4 w
  have h₁ := Exec.binary I s .shl 5 5 7 (by simp)
  have h₂ := Exec.binary I s₁ .sub 6 0 7 (by simp)
  have h₃ := Exec.binary I s₂ .shl 4 4 6 (by simp)
  have h₄ := Exec.binary I s₃ .sub 4 4 1 (by simp)
  have hv : s₄.reg 5 = v := by simp [s₄,s₃,s₂,s₁,Frame.put,Function.update]
  have h₅ := Exec.binary I s₄ .div 4 4 5 (by rw [hv];intro;unfold v;positivity)
  have h₆ := Exec.binary I s₅ .add 6 4 1 (by simp)
  rw [hs.den,he] at h₁
  rw [show s₁.reg 0 = 0 by simpa [s₁,Frame.put,Function.update] using hs.zero,
    show s₁.reg 7 = e by simpa [s₁,Frame.put,Function.update] using he,
    show evaluateInt .sub 0 e = -e by simp [evaluateInt]] at h₂
  rw [show s₂.reg 4 = a by simpa [s₂,s₁,Frame.put,Function.update] using hs.num,
    show s₂.reg 6 = -e by simp [s₂,Frame.put]] at h₃
  have one : s₃.reg 1 = 1 := by simpa [s₃,s₂,s₁,Frame.put,Function.update] using hs.one
  rw [show s₃.reg 4 = u by simp [s₃,Frame.put],one] at h₄
  rw [show s₄.reg 4 = u-1 by simp [s₄,Frame.put],hv] at h₅
  rw [show s₅.reg 4 = w by simp [s₅,Frame.put],
    show s₅.reg 1 = 1 by simpa [s₅,s₄,Frame.put,Function.update] using one] at h₆
  refine ⟨s₅.put 6 (w+1),(h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))).weaken ?_,?_⟩
  · change _ ≤ price .shl b e + price .sub 0 e + price .shl a (-e) + price .sub u 1 +
      price .div (u-1) v + price .add w 1 + 2*bits (w+1) + 6
    omega
  · refine ⟨?_,?_,rfl⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Round.full_values (b := b) h ha
      simp only [Frame.put,Function.update_self]
      unfold w u v
      rw [h₁,h₂,h₃,h₄,h₅]
    · intro r h₄ h₅ h₆
      simp [s₅,s₄,s₃,s₂,s₁,Frame.put,Function.update,h₄,h₅,h₆]

theorem rounded_spec (hs : Args s a b) (he : s.reg 7 = e) (ha : 0 < a) (hb : 0 < b) :
    ∃ t, Exec I rounded s t (fee (Round.budget a b e)) ∧ Result s t (Round.quotient a b e) := by
  let u := s.put 6 a.size
  have h₁ := Exec.size I s 6 4
  rw [hs.num,Int.natAbs_natCast] at h₁
  have hu : Args u a b := by
    rcases hs with ⟨h₀,h₁,h₄,h₅⟩
    constructor <;> simp [u,Frame.put,Function.update,h₀,h₁,h₄,h₅]
  have hu₇ : u.reg 7 = e := by simpa [u,Frame.put,Function.update] using he
  have hu₆ : u.reg 6 = a.size := by simp [u,Frame.put]
  have hc : small.cost u = bits e + bits a.size + 1 := by simp [small,Test.cost,hu₇,hu₆]
  have hv : bits (a.size:ℤ) ≤ bits a := by simpa using Round.width_size (a:ℤ)
  by_cases h : e < (a.size:ℤ)
  · obtain ⟨t,ht,hr⟩ := divide_spec (I := I) hu hu₇ ha hb h
    have hh : small.eval u = true := by simp [small,Test.eval,compareInt,hu₇,hu₆,h]
    refine ⟨t,(h₁.seq (Exec.yes hh ht)).weaken ?_,hr.value,?_,hr.out⟩
    · have h₀ := Round.extra_bound h ha hb
      let k := Round.budget a b e
      have hh : fee k = 97*k*((3*k).log2+1)^2 + 3*k*((3*k).log2+1)^2 :=
        by unfold fee Round.chargeBound;ring
      have hk : 97*k ≤ 97*k*((3*k).log2+1)^2 :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
      rw [hc,hh]
      unfold k at *
      unfold Round.budget at *
      omega
    · intro r h₄ h₅ h₆
      rw [hr.reg _ h₄ h₅ h₆]
      simp [u,Frame.put,Function.update,h₆]
  · have hh : small.eval u = false := by simp [small,Test.eval,compareInt,hu₇,hu₆,h]
    have hm := Exec.move I u 6 1
    rw [hu.one] at hm
    refine ⟨_,(h₁.seq (Exec.no hh hm)).weaken ?_,?_,?_,rfl⟩
    · rw [hc,show bits 1 = 2 by rfl]
      apply le_trans _ (linear _)
      unfold Round.budget
      omega
    · simp [Frame.put,Round.quotient,le_of_not_gt h]
    · intro r h₄ h₅ h₆
      simp [u,Frame.put,Function.update,h₆]

end DSA.RAM.Height
