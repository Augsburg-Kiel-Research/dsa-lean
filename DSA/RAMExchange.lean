/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMProducts

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

def setPair (r q : Reg) : Cmd := .atom (.storeInt 7 r) ▷ .atom (.storeInt 8 q)
def pair (s : Store) (a b : ℕ) (u : ℕ × ℕ) := (s.write a u.1).write b u.2

def exchange : Cmd :=
  .cond ⟨.equal,4,5⟩
    (.cond ⟨.less,15,16⟩ (setPair 9 10) (setPair 10 9))
    (.cond ⟨.less,16,15⟩ (setPair 10 9) (setPair 9 10))

def chosen (v : Key) (h d i j : ℕ) := if d = h then cmp v i j else cmp v j i

variable {a b h d : ℕ}

theorem store_pair (I : Input) (ha : s.reg 7 = a) (hb : s.reg 8 = b)
    (r q : Reg) (hr : s.reg r = i) (hq : s.reg q = j) :
    Exec I (setPair r q) s (pair s a b (i,j)) (bits a+2*bits i+1+(bits b+2*bits j+1)) := by
  have he := Exec.store I s 7 r a ha
  rw [hr] at he
  have hh := Exec.store I (s.write a i) 8 q b hb
  rw [show (s.write a i).reg q = j from hq] at hh
  exact he.seq hh

def exchangeBill (n : ℕ) (v : Key) (i j : ℕ) :=
  10*(cap n+1)+2*(weight v i+weight v j)

theorem exchange_spec (I : Input) (ha : s.reg 7 = a) (hb : s.reg 8 = b)
    (hi : s.reg 9 = i) (hj : s.reg 10 = j) (hh : s.reg 4 = h) (hd : s.reg 5 = d)
    (hl : s.reg 15 = crossProd (v i) (v j)) (hr : s.reg 16 = crossProd (v j) (v i))
    (h₁ : i < n) (h₂ : j < n) (h₃ : a < n) (h₄ : b < n) (h₅ : h ≤ n) (h₆ : d ≤ n) :
    Exec I exchange s (pair s a b (chosen v h d i j)) (exchangeBill n v i j) := by
  have h₇ := store_pair I ha hb 9 10 hi hj
  have h₈ := store_pair I ha hb 10 9 hj hi
  have ht : (Test.mk .equal 4 5).eval s = decide (d = h) := by
    simp [Test.eval,compareInt,hh,hd,eq_comm]
  have hx : (Test.mk .less 15 16).eval s = decide (v i < v j) := by
    simp [Test.eval,compareInt,hl,hr,crossProd,cross]
  have hy : (Test.mk .less 16 15).eval s = decide (v j < v i) := by
    simp [Test.eval,compareInt,hl,hr,crossProd,cross]
  have hL : bits (crossProd (v i) (v j)) ≤ bits (v i).num + bits (v j).den := product _ _
  have hR : bits (crossProd (v j) (v i)) ≤ bits (v j).num + bits (v i).den := product _ _
  have := short (n := n) (i := i) (by omega)
  have := short (n := n) (i := j) (by omega)
  have := short (n := n) (i := a) (by omega)
  have := short (n := n) (i := b) (by omega)
  have := short (n := n) (i := h) (by omega)
  have := short (n := n) (i := d) (by omega)
  unfold exchange chosen
  split
  · rename_i he
    rw [Network.cmp]
    split
    · rename_i hc
      refine Exec.weaken (.yes (by simp [ht,he]) (.yes (by simp [hx,hc]) h₇)) ?_
      simp only [Test.cost,hh,hd,hl,hr,exchangeBill,weight]
      omega
    · rename_i hc
      refine Exec.weaken (.yes (by simp [ht,he]) (.no (by simp [hx,hc]) h₈)) ?_
      simp only [Test.cost,hh,hd,hl,hr,exchangeBill,weight]
      omega
  · rename_i he
    rw [Network.cmp]
    split
    · rename_i hc
      refine Exec.weaken (.no (by simp [ht,he]) (.yes (by simp [hy,hc]) h₈)) ?_
      simp only [Test.cost,hh,hd,hl,hr,exchangeBill,weight]
      omega
    · rename_i hc
      refine Exec.weaken (.no (by simp [ht,he]) (.no (by simp [hy,hc]) h₇)) ?_
      simp only [Test.cost,hh,hd,hl,hr,exchangeBill,weight]
      omega

end DSA.RAM.Sorting
