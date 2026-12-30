/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupExpand

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

variable {u : Call ι} {S : Finset ι}

def price (C : Config ι B) := C.rate + 128*(C.R+1)
def allowance (C : Config ι B) (r : ℕ) (c : Call ι) :=
  price C * ((3*r+1)*c.size+1)

omit [Fintype ι] [DecidableEq ι] in
theorem fee_le (R : ℕ) (c : Call ι) : fee R c ≤ 3*c.size+3*R+35 := by
  unfold fee charge Call.size
  omega

omit [DecidableEq ι] in
theorem pop_le (C : Config ι B) (r : ℕ) (c : Call ι) :
    fee C.R c + (1+0) + 1 ≤ allowance C r c := by
  have hh : c.size+1 ≤ (3*r+1)*c.size+1 := by rw [add_mul,one_mul];omega
  apply le_trans _ (Nat.mul_le_mul_left (price C) hh)
  have := fee_le C.R c
  unfold price
  rw [add_mul]
  nlinarith [Nat.zero_le (C.R*c.size),Nat.zero_le (C.rate*c.size)]

theorem step_le (hg : Legal C (r+1) A c) :
    fee C.R c + (1+expense C c) + 1 ≤ price C * (c.size+1) := by
  obtain ⟨_,_,_,hs⟩ := hg.fork
  have he := hg.output.1
  have ht : c.todo.length ≤ c.size := by unfold Call.size;omega
  have hl := fee_le C.R (C.children c).left
  have hr := fee_le C.R (C.children c).right
  have hc := fee_le C.R c
  rw [price,add_mul,mul_add (128*_)]
  have hn := hg.price
  have hw : 128*c.size ≤ 128*(C.R+1)*c.size := Nat.mul_le_mul_right _ (by omega)
  unfold expense openCost
  omega

theorem fork_le (hg : Legal C (r+1) A c) (hne : c.todo ≠ []) :
    fee C.R c + (1+expense C c) + 1 +
      allowance C r (C.children c).left + allowance C r (C.children c).right ≤
      allowance C (r+1) c := by
  obtain ⟨_,_,_,hs⟩ := hg.fork
  have h : 0 < c.size := by
    have := List.length_pos_iff.mpr hne
    unfold Call.size
    omega
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (step_le hg) _) _)
  unfold allowance
  rw [← mul_add,← mul_add]
  apply Nat.mul_le_mul_left
  have ht := Nat.mul_le_mul_left (3*r+1) hs
  rw [mul_add] at ht
  rw [show 3*(r+1)+1 = (3*r+1)+3 by omega,add_mul (3*r+1)]
  omega

def total (C : Config ι B) :=
   price C * ((3*C.maxDepth+2)*(2*C.N)+2) + 1

theorem total_le (hg : Legal C r A c) (hc : c.past.moving = []) :
    fee C.R c + (allowance C r c + 1) ≤ total C := by
  have he : c.size ≤ 2*C.N := by
    simpa [Call.size,hc] using Nat.mul_le_mul_left 2 (C.length hg.ready.records)
  have hh := pop_le C 0 c
  have ht := Nat.mul_le_mul (show 3*r+2 ≤ 3*C.maxDepth+2 by have := hg.depth;omega) he
  have hp : allowance C 0 c + allowance C r c ≤ price C * ((3*C.maxDepth+2)*(2*C.N)+2) := by
    unfold allowance
    rw [← mul_add]
    apply Nat.mul_le_mul_left
    rw [show 3*r+2 = 3*r+1+1 by omega,add_mul (3*r+1)] at ht
    omega
  unfold total
  omega

end Frames
end DSA.RAM.Grouping
