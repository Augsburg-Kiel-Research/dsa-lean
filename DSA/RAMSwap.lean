/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMExchange

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a b d h : ℕ}

def prepare : Cmd :=
  .atom (.intMove 7 6) ▷ .atom (.intBinary .add 8 6 5) ▷
  .atom (.loadInt 9 7) ▷ .atom (.loadInt 10 8)

def swapBlock : Cmd := prepare ▷ products ▷ exchange

structure Control (s : Store) (n h d a : ℕ) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  two : s.reg 2 = 2
  count : s.reg 3 = n
  half : s.reg 4 = h
  stride : s.reg 5 = d
  index : s.reg 6 = a

theorem Control.same (hc : Control s n h d a) (hs : Same 7 s t) : Control t n h d a :=
  ⟨(hs.reg 0 (by decide)).trans hc.zero,(hs.reg 1 (by decide)).trans hc.one,
    (hs.reg 2 (by decide)).trans hc.two,(hs.reg 3 (by decide)).trans hc.count,
    (hs.reg 4 (by decide)).trans hc.half,(hs.reg 5 (by decide)).trans hc.stride,
    (hs.reg 6 (by decide)).trans hc.index⟩

theorem prepare_spec (I : Input) (hc : Control s n h d a)
    (hi : s.mem a = i) (hj : s.mem (a+d) = j) (hn : a+d < n) (h₁ : i < n) (h₂ : j < n) :
    ∃ t, Exec I prepare s t (12*(cap n+1)) ∧ Same 7 s t ∧
      t.reg 7 = a ∧ t.reg 8 = ↑(a+d:ℕ) ∧ t.reg 9 = i ∧ t.reg 10 = j := by
  let x := s.put 7 a
  let y := x.put 8 (a+d:ℕ)
  let z := y.put 9 i
  have he := Exec.move I s 7 6
  rw [hc.index] at he
  have hf := Exec.binary I x .add 8 6 5 (by simp)
  have hs : Same 7 s x := (Same.refl _ s).put 7 _ (by decide)
  rw [(hc.same hs).index,(hc.same hs).stride,
    show evaluateInt .add a d = ↑(a+d:ℕ) by simp [evaluateInt]] at hf
  have hg := Exec.load I y 9 7 a (by simp [y,x,Frame.put,Function.update])
  rw [show y.mem a = (i:ℤ) from hi] at hg
  have hh := Exec.load I z 10 8 (a+d) (by simp [z,y,Frame.put,Function.update])
  rw [show z.mem (a+d) = (j:ℤ) from hj] at hh
  refine ⟨_,(he.seq (hf.seq (hg.seq hh))).weaken ?_,?_,?_⟩
  · rw [add_price]
    have := short (n := n) (i := i) (by omega)
    have := short (n := n) (i := j) (by omega)
    have := short (n := n) (i := a) (by omega)
    have := short (n := n) (i := d) (by omega)
    have := short (n := n) (i := a+d) (by omega)
    omega
  · exact ((hs.put 8 _ (by decide)).put 9 _ (by decide)).put 10 _ (by decide)
  · simp [x,y,z,Frame.put,Function.update]

def swapCost (n L c : ℕ) := 12*(cap n+1)+(bill n L c+(10*(cap n+1)+2*c))

theorem swap_spec (hp : Packed I v n) (hc : Control s n h d a)
    (hi : s.mem a = i) (hj : s.mem (a+d) = j) (hn : a+d < n) (h₁ : i < n) (h₂ : j < n)
    (hh : h ≤ n) (hl : weight v i+weight v j ≤ L) :
    ∃ t, Exec I swapBlock s t (swapCost n L (weight v i+weight v j)) ∧
      Control t n h d a ∧ t.out = s.out ∧ t.mem = (pair s a (a+d) (chosen v h d i j)).mem := by
  obtain ⟨x,he,hs,ha,hb,hx,hy⟩ := prepare_spec I hc hi hj hn h₁ h₂
  obtain ⟨y,hf,ht,hu,hv⟩ := multiply hp h₁ h₂ hx hy (hc.same hs).one hl
  have hc' := hc.same (hs.trans (ht.mono (by decide)))
  have hg := exchange_spec I ((ht.reg 7 (by decide)).trans ha) ((ht.reg 8 (by decide)).trans hb)
    ((ht.reg 9 (by decide)).trans hx) ((ht.reg 10 (by decide)).trans hy) hc'.half hc'.stride hu hv
    h₁ h₂ (by omega) hn hh (by omega)
  refine ⟨_,he.seq (hf.seq hg),⟨hc'.zero,hc'.one,hc'.two,hc'.count,hc'.half,hc'.stride,hc'.index⟩,ht.out.trans hs.out,?_⟩
  simp only [pair,Frame.write,ht.mem,hs.mem]

end DSA.RAM.Sorting
