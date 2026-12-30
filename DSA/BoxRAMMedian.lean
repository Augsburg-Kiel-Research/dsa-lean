/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRow

@[expose] public section

/-!
# Reading the median arrival by its address

The two words per request allow direct addressing of the upper
median. The load uses the integer quotient specified by the RAM.
-/
namespace DSA.RAM.Marks
open Block
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store}

def middle : Cmd :=
  .atom (.intConst 6 2) ▷ .atom (.intBinary .div 7 4 6) ▷
  .atom (.intBinary .add 7 7 7) ▷ .atom (.intBinary .add 7 7 1) ▷
  .atom (.inputWord 7 7) ▷ .atom (.emit 7)

def jump : Cmd :=
  .atom (.intBinary .add 4 4 4) ▷ .atom (.intBinary .add 4 4 1) ▷ .atom (.intMove 2 4)

theorem half (n : ℕ) : evaluateInt .div n 2 = (n/2:ℕ) := by
  rw [evaluateInt,Int.natCast_ediv]
  rfl

theorem half_price (hn : n ≤ W) (hw : 2 ≤ W) :
    price .div n 2 ≤ 3*width W*Recover.logs W := by
  have ha := narrow hn
  have hb : bits 2 ≤ width W := narrow hw
  have hc := narrow ((Nat.div_le_self n 2).trans hn)
  let m := bits n + bits 2 + bits (n/2:ℕ)
  have hh : m ≤ 3*width W := by unfold m;omega
  have h₀ : m ≠ 0 := by unfold m bits;omega
  have hg : m.log2 ≤ (3*width W).log2 :=
    Nat.le_of_lt_succ ((Nat.log2_lt h₀).mpr (hh.trans_lt Nat.lt_log2_self))
  rw [price,half]
  exact Nat.mul_le_mul hh (Nat.pow_le_pow_left (Nat.succ_le_succ hg) _)

theorem middle_spec (h : Base I n 1 s) (hn : 0 < n) (ha : 1+2*n ≤ I.size)
    (hi : I.size ≤ W) (hj : 1+2*(n/2) < I.size) (he : I[1+2*(n/2)] = (j:ℤ)) (hw : j ≤ W) :
    ∃ t, Exec I middle s t (24*width W + 3*width W*Recover.logs W) ∧ Base I n 1 t ∧
      t.out = (j:ℤ)::s.out := by
  let a := s.put 6 2
  let b := a.put 7 (n/2:ℕ)
  let c := b.put 7 (2*(n/2):ℕ)
  let d := c.put 7 (1+2*(n/2):ℕ)
  let e := d.put 7 j
  have h₁ := Exec.const I s 6 2
  have h₂ := Exec.binary I a .div 7 4 6 (by simp [a,Frame.put])
  rw [show a.reg 4 = n by simp [a,Frame.put,Function.update,h.size],
    show a.reg 6 = 2 by simp [a,Frame.put],half] at h₂
  have h₃ := Exec.binary I b .add 7 7 7 (by simp)
  rw [show b.reg 7 = (n/2:ℕ) by simp [b,Frame.put],
    show evaluateInt .add (n/2:ℕ) (n/2:ℕ) = (2*(n/2):ℕ) by simp [evaluateInt,two_mul]] at h₃
  have h₄ := Exec.binary I c .add 7 7 1 (by simp)
  rw [show c.reg 7 = (2*(n/2):ℕ) by simp [c,Frame.put],
    show c.reg 1 = 1 by simp [c,b,a,Frame.put,Function.update,h.one],
    show evaluateInt .add (2*(n/2):ℕ) 1 = (1+2*(n/2):ℕ) by simp [evaluateInt,add_comm]] at h₄
  have h₅ := Exec.read I d 7 7 _ (by simp [d,Frame.put]) hj
  rw [he] at h₅
  have h₆ := Exec.emit I e 7
  rw [show e.reg 7 = j by simp [e,Frame.put]] at h₆
  refine ⟨_,(h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))).weaken ?_,?_,rfl⟩
  · have := half_price (n:=n) (W:=W) (by omega) (by omega)
    have := Strips.add_price (i:=n/2) (j:=n/2) (W:=W) (by omega)
    have := Strips.inc_price (i:=2*(n/2)) (W:=W) (by omega)
    have := narrow (hj.le.trans hi)
    have := narrow hw
    have := two W
    rw [show bits 2 = 3 from rfl]
    omega
  · constructor <;> simp [e,d,c,b,a,Frame.put,Frame.send,Function.update,
      h.zero,h.one,h.addr,h.span,h.size]

theorem jump_spec (h : Base I n 1 s) (ha : 1+2*n ≤ I.size) (hi : I.size ≤ W) :
    ∃ t, Exec I jump s t (12*width W) ∧ Base I (1+2*n) (1+2*n) t ∧ t.out = s.out := by
  let a := s.put 4 (2*n:ℕ)
  let b := a.put 4 (1+2*n:ℕ)
  have h₁ := Exec.binary I s .add 4 4 4 (by simp)
  rw [h.size,show evaluateInt .add n n = (2*n:ℕ) by simp [evaluateInt,two_mul]] at h₁
  have h₂ := Exec.binary I a .add 4 4 1 (by simp)
  rw [show a.reg 4 = (2*n:ℕ) by simp [a,Frame.put],
    show a.reg 1 = 1 by simp [a,Frame.put,Function.update,h.one],
    show evaluateInt .add (2*n:ℕ) 1 = (1+2*n:ℕ) by simp [evaluateInt,add_comm]] at h₂
  have h₃ := Exec.move I b 2 4
  rw [show b.reg 4 = (1+2*n:ℕ) by simp [b,Frame.put]] at h₃
  refine ⟨_,(h₁.seq (h₂.seq h₃)).weaken ?_,?_,rfl⟩
  · have := Strips.add_price (i:=n) (j:=n) (W:=W) (by omega)
    have := Strips.inc_price (i:=2*n) (W:=W) (by omega)
    have := narrow (ha.trans hi)
    have := two W
    omega
  · constructor <;> simp [b,a,Frame.put,Function.update,h.zero,h.one,h.span]

end DSA.RAM.Marks
