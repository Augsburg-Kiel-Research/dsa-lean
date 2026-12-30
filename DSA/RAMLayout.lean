/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMBlock

@[expose] public section

namespace DSA.RAM.Block

variable {p : Program} {I : Input} {pc u v m n : ℕ}

def Located (p : Program) (pc : ℕ) (l : List (Instruction p.regs)) :=
  ∃ x y, x.length = pc ∧ p.code.toList = x ++ l ++ y

namespace Located

variable {a b : List (Instruction p.regs)} {i : Instruction p.regs}

theorem left (h : Located p pc (a ++ b)) : Located p pc a := by
  obtain ⟨x,y,hx,he⟩ := h
  exact ⟨x,b++y,hx,by simp [he]⟩

theorem right (h : Located p pc (a ++ b)) : Located p (pc+a.length) b := by
  obtain ⟨x,y,hx,he⟩ := h
  exact ⟨x++a,y,by simp [hx],by simp [he]⟩

theorem split (h : Located p pc (a ++ b)) :
    Located p pc a ∧ Located p (pc+a.length) b := ⟨h.left,h.right⟩

theorem head (h : Located p pc (i::a)) : p.code[pc]? = some i := by
  obtain ⟨x,y,rfl,he⟩ := h
  rw [← Array.getElem?_toList,he,List.append_assoc,List.getElem?_append_right le_rfl]
  simp

theorem tail (h : Located p pc (i::a)) : Located p (pc+1) a :=
  right (a := [i]) (b := a) h

theorem bound (h : Located p pc a) : pc + a.length ≤ p.code.size := by
  obtain ⟨x,y,rfl,he⟩ := h
  rw [← Array.length_toList,he,List.length_append,List.length_append]
  omega

end Located

variable {k : ℕ}

theorem installed (b : Block k) :
    Located b.program 0 (b.code 0) := by
  refine ⟨[],[Instruction.halt],rfl,?_⟩
  change ((b.code 0 ++ [Instruction.halt]).toArray).toList = ([] : List (Instruction k)) ++ b.code 0 ++ [Instruction.halt]
  simp

theorem terminator (b : Block k) :
    b.program.code[b.len]? = some .halt := by
  have hh : Located b.program b.len [Instruction.halt] := by
    refine ⟨b.code 0,[],code_len _ _,?_⟩
    change ((b.code 0 ++ [Instruction.halt]).toArray).toList = b.code 0 ++ [Instruction.halt] ++ ([] : List (Instruction k))
    simp
  exact hh.head

theorem range_bound {a : Block p.regs} (h : Located p pc (a.code pc)) :
    pc + a.len ≤ p.code.size := by simpa only [code_len] using h.bound

def penalty (p : Program) := 2*bits p.code.size+1

theorem label_bits (h : pc ≤ p.code.size) : bits pc ≤ bits p.code.size := by
  simpa only [bits,Int.natAbs_natCast] using Nat.succ_le_succ (Nat.size_le_size h)

end DSA.RAM.Block
