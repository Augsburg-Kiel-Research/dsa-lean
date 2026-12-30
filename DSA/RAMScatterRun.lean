/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMScatterStep
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

def dataBits (n : ℕ) (v : ℕ → ℤ) := ∑ i ∈ range n, bits (v i)
def bound (n : ℕ) (v : ℕ → ℤ) := 20*(n+1)*(word n + 1)+4*dataBits n v

theorem store_all (ha : ∀ i < n, a i < n) (hd : ∀ i < n, ∀ j < i, a j ≠ a i) :
    ∃ s, Exec (source n a v) scatter {} s (bound n v) ∧ Inv n a v n s := by
  let I := source n a v
  let x := ({} : Frame 5).put 1 1
  let y := x.put 2 I.size
  have he : I.size = 2*n := size ..
  have h : Inv n a v 0 y := by
    refine ⟨rfl,rfl,?_,rfl,by simp⟩
    simp [y,Frame.put,he]
  obtain ⟨s,hs,hh⟩ := iterate (t := guard) (c := 2*word n + 1) (Inv n a v) (bill n v)
    (fun _ hi _ hx => check hi hx) (fun i hi _ hx => next hi (ha i hi) (hd i hi) hx) h
  have hh₁ := Exec.const I ({} : Frame 5) 1 1
  have hh₂ := Exec.length I x 2
  refine ⟨s,(hh₁.seq (hh₂.seq hs)).weaken ?_,hh⟩
  have hb : bits 1 = 2 := rfl
  rw [hb,he]
  simp only [bill,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,bound,dataBits,word]
  simp only [Nat.cast_id]
  ring_nf
  omega

def emitBody : Block 5 :=
  .atom (.loadInt 4 0) ▷ .atom (.emit 4) ▷ .atom (.intBinary .add 0 0 1)

def writeBack : Block 5 :=
  .atom (.intConst 0 0) ▷ .atom (.intConst 3 2) ▷
  .atom (.intBinary .div 2 2 3) ▷ .loop guard emitBody

structure Reading (n : ℕ) (w : ℕ → ℤ) (i : ℕ) (s : Frame 5) : Prop where
  loc : s.reg 0 = i
  one : s.reg 1 = 1
  limit : s.reg 2 = n
  sent : s.out = ((List.range i).map w).reverse
  saved : ∀ j < n, s.mem j = w j

variable {w : ℕ → ℤ} {I : Input}

theorem emit_next {i : ℕ} (hi : i < n) {s : Frame 5} (h : Reading n w i s) :
    ∃ y, Exec I emitBody s y (bill n w i) ∧ Reading n w (i+1) y := by
  let u := s.put 4 (w i)
  let t := u.send (w i)
  have he₁ := Exec.load I s 4 0 i h.loc
  rw [h.saved i hi] at he₁
  have he₂ := Exec.emit I u 4
  have hu : u.reg 4 = w i := by simp [u,Frame.put]
  rw [hu] at he₂
  have he₃ := Exec.binary I t .add 0 0 1 (by simp)
  have ht : t.reg 0 = i := by simpa [t,u,Frame.put,Frame.send,Function.update] using h.loc
  have ht' : t.reg 1 = 1 := by simpa [t,u,Frame.put,Frame.send,Function.update] using h.one
  rw [ht,ht',show evaluateInt .add i 1 = ↑(i+1:ℕ) by simp [evaluateInt]] at he₃
  refine ⟨_,(he₁.seq (he₂.seq he₃)).weaken ?_,?_⟩
  · have hp : price .add i 1 = bits i + 2 + bits (i+1:ℕ) := by
      change bits i + bits 1 + bits ((i:ℤ)+1) = _
      rw [Nat.cast_add,Nat.cast_one]
      rfl
    rw [hp,bill]
    have := le_word (n := n) (i := i) (by omega)
    have := le_word (n := n) (i := i+1) (by omega)
    omega
  · refine ⟨by simp [Frame.put],?_,?_,?_,h.saved⟩
    · simpa [Frame.put,Function.update] using ht'
    · simpa [t,u,Frame.put,Frame.send,Function.update] using h.limit
    · simp [t,u,Frame.put,Frame.send,h.sent,List.range_succ]

end DSA.RAM.Scatter
