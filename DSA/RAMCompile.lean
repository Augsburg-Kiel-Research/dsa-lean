/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMAtom

@[expose] public section

namespace DSA.RAM.Block

variable {p : Program} {I : Input} {pc u v m n : ℕ}

variable {a : Block p.regs} {x y : Frame p.regs}

theorem compile (h : Exec I a x y m) (hl : Located p pc (a.code pc)) :
    Path p I pc x (pc+a.len) y m := by
  induction h generalizing pc with
  | skip => exact Path.refl
  | atom hi ok => exact Path.atom hi ok hl.head
  | @seq a b s u v m n ha hb ia ib =>
    rw [code] at hl
    have hr := hl.right
    rw [code_len] at hr
    rw [len,← Nat.add_assoc]
    exact (ia hl.left).trans (ib hr)
  | @yes t a b s u m ht ha ia =>
    have hlim := range_bound hl
    rw [len] at hlim
    rw [code] at hl
    have h₁ := Path.branch (x := s) (I := I) t hl.head (by omega) (by omega)
    rw [ht,ite_eq_left rfl] at h₁
    have hj := hl.tail.left.right
    rw [code_len] at hj
    have h₂ := ia hl.tail.left.left
    have h₃ := Path.jump (I := I) (x := u) hj.head (by omega)
    rw [len,show pc+(1+a.len+1+b.len) = pc+1+a.len+1+b.len by omega]
    exact (h₁.trans h₂).trans h₃
  | @no t a b s u n ht hb ib =>
    have hlim := range_bound hl
    rw [len] at hlim
    rw [code] at hl
    have h₁ := Path.branch (x := s) (I := I) t hl.head (by omega) (by omega)
    simp only [ht,Bool.false_eq_true,↓reduceIte] at h₁
    have hh := hl.tail.right
    rw [List.length_append,code_len,List.length_singleton,← Nat.add_assoc] at hh
    rw [len,show pc+(1+a.len+1+b.len) = pc+1+a.len+1+b.len by omega]
    exact h₁.trans (ib hh)
  | @done t a s ht =>
    have hlim := range_bound hl
    rw [len] at hlim
    rw [code] at hl
    have h₁ := Path.branch (x := s) (I := I) t hl.head (by omega) (by omega)
    simp only [ht,Bool.false_eq_true,↓reduceIte] at h₁
    rw [len,show pc+(1+a.len+1) = pc+1+a.len+1 by omega]
    exact h₁
  | @more t a s u v m n ht ha hb ia ib =>
    have hlim := range_bound hl
    rw [len] at hlim
    have h₄ := ib hl
    rw [code] at hl
    have h₁ := Path.branch (x := s) (I := I) t hl.head (by omega) (by omega)
    rw [ht,ite_eq_left rfl] at h₁
    have hj := hl.tail.right
    rw [code_len] at hj
    have h₂ := ia hl.tail.left
    have h₃ := Path.jump (I := I) (x := u) hj.head (by omega)
    exact ((h₁.trans h₂).trans h₃).trans h₄
  | weaken _ h ih => exact (ih hl).weaken h

end DSA.RAM.Block
