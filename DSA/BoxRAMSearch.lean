/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPool

@[expose] public section

/-!
# Finding the first free row

The inner loop reads successive stop times until the current
arrival is at least the stored value. Thus it can reuse a row
immediately at a departure. No test of a future interval is needed.
-/
namespace DSA.RAM.Rows
open Block Finset
open Box (here)
open Box.Algorithm
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r c m : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {F G : Finset ℕ}

structure Current (I : Input) (n a x y : ℕ) (s : Store) : Prop extends Base I n a s where
  start : s.reg 5 = x
  stop : s.reg 6 = y

structure Probe (I : Input) (n a x y k : ℕ) (s : Store) : Prop extends Current I n a x y s where
  atRow : s.reg 7 = k
  value : s.reg 8 = s.mem k

variable {x y : ℕ}

def init : Cmd := .atom (.intConst 7 0) ▷ .atom (.loadInt 8 7)
def advance : Cmd := .atom (.intBinary .add 7 7 1) ▷ .atom (.loadInt 8 7)
def taken : Test 12 := ⟨.less,5,8⟩
def seek : Cmd := .loop taken advance
def search : Cmd := init ▷ seek

theorem init_spec (h : Current I n a x y s) (h₀ : bits (s.mem 0) ≤ width W) :
    ∃ t, Exec I init s t (8*width W) ∧ Probe I n a x y 0 t ∧ t.mem = s.mem ∧ t.out = s.out := by
  have he := Exec.const I s 7 0
  have hf := Exec.load I (s.put 7 0) 8 7 0 (by simp [Frame.put])
  refine ⟨_,(he.seq hf).weaken ?_,?_,rfl,rfl⟩
  · have := two W
    rw [show bits (0:ℕ) = 1 from rfl,show bits 0 = 1 from rfl,
      show (s.put 7 0).mem 0 = s.mem 0 from rfl]
    omega
  · refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.start,h.stop]

theorem advance_spec (h : Probe I n a x y k s) (hk : k+1 ≤ W)
    (hu : bits (s.mem (k+1)) ≤ width W) :
    ∃ t, Exec I advance s t (8*width W) ∧ Probe I n a x y (k+1) t ∧
      t.mem = s.mem ∧ t.out = s.out := by
  have he := Exec.binary I s .add 7 7 1 (by simp)
  rw [h.atRow,h.one,show evaluateInt .add k 1 = (k+1:ℕ) by simp [evaluateInt]] at he
  let v := s.put 7 (k+1:ℕ)
  have hf := Exec.load I v 8 7 (k+1) (by simp [v,Frame.put])
  refine ⟨_,(he.seq hf).weaken ?_,?_,rfl,rfl⟩
  · have := Strips.inc_price hk
    have := narrow hk
    have := two W
    rw [show v.mem (k+1) = s.mem (k+1) from rfl]
    omega
  · refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp [v,Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.start,h.stop]

theorem seek_spec (h : Probe I n a x y k s) (hx : x ≤ W) (hf : fresh F ≤ W)
    (hb : ∀ i, bits (s.mem i) ≤ width W) (hs : ∀ i, (x:ℤ) < s.mem i ↔ i ∈ F)
    (hk : k ≤ fresh F) :
    ∃ t, Exec I seek s t ((fresh F-k+1)*(16*width W)) ∧ Probe I n a x y (fresh F) t ∧
      t.mem = s.mem ∧ t.out = s.out := by
  induction hk using Nat.decreasingInduction generalizing s with
  | self =>
    have hg : taken.eval s = false := by simp [taken,Test.eval,h.start,h.value,compareInt,hs,fresh_free]
    refine ⟨s,(Exec.done hg).weaken ?_,h,rfl,rfl⟩
    simp only [Test.cost,taken,h.start,h.value,Nat.sub_self,zero_add,one_mul]
    have := hb (fresh F)
    have := narrow hx
    have := two W
    omega
  | of_succ k hk ih =>
    have hg : taken.eval s = true := by
      simp [taken,Test.eval,h.start,h.value,compareInt,hs,below_fresh (show k < fresh F from hk)]
    obtain ⟨u,he,hu,hm,ho⟩ := advance_spec h ((Nat.succ_le_of_lt hk).trans hf) (hb _)
    obtain ⟨t,hg',ht,hm',ho'⟩ := ih hu (by rw [hm];exact hb) (by rw [hm];exact hs)
    refine ⟨t,(Exec.more hg he hg').weaken ?_,ht,hm'.trans hm,ho'.trans ho⟩
    rw [show fresh F-k+1 = (fresh F-(k+1)+1)+1 by omega,Nat.succ_mul (fresh F-(k+1)+1)]
    simp only [Test.cost,taken,h.start,h.value]
    have := hb k
    have := narrow hx
    have := two W
    omega

theorem search_spec (h : Current I n a x y s) (hx : x ≤ W) (hf : fresh F ≤ W)
    (hb : ∀ i, bits (s.mem i) ≤ width W) (hs : ∀ i, (x:ℤ) < s.mem i ↔ i ∈ F) :
    ∃ t, Exec I search s t ((fresh F+2)*(16*width W)) ∧ Current I n a x y t ∧
      t.reg 7 = fresh F ∧ t.mem = s.mem ∧ t.out = s.out := by
  obtain ⟨u,he,hu,hm,ho⟩ := init_spec h (hb _)
  obtain ⟨t,hg,ht,hm',ho'⟩ := seek_spec hu hx hf (by rw [hm];exact hb) (by rw [hm];exact hs)
    (Nat.zero_le _)
  refine ⟨t,(he.seq hg).weaken ?_,ht.toCurrent,ht.atRow,hm'.trans hm,ho'.trans ho⟩
  rw [Nat.sub_zero,Nat.succ_mul (fresh F+1)]
  omega

end DSA.RAM.Rows
