/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMWidths

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

open Finset

def init : Cmd :=
  .atom (.intConst 1 1) ▷ .atom (.intConst 2 2) ▷ .atom (.inputSize 3) ▷
  .atom (.intBinary .div 3 3 2) ▷ .atom (.intConst 4 1)

theorem init_spec (hp : Packed I v n) :
    ∃ s, Exec I init {} s (20+cap n+divideCost n) ∧ Control s n 1 0 0 ∧ s.out = [] := by
  let a := ({} : Store).put 1 1
  let b := a.put 2 2
  let c := b.put 3 (2*n:ℕ)
  let d := c.put 3 n
  have he := Exec.length I b 3
  rw [hp.size] at he
  have hf := Exec.binary I c .div 3 3 2 (by simp [c,b,Frame.put,Function.update])
  rw [show c.reg 3 = (2*n:ℕ) by simp [c,Frame.put],
      show c.reg 2 = 2 by simp [c,b,Frame.put,Function.update],
      show evaluateInt .div (2*n:ℕ) 2 = (n:ℤ) from halved _] at hf
  refine ⟨_,((Exec.const I ({} : Store) 1 1).seq ((Exec.const I a 2 2).seq
    (he.seq (hf.seq (Exec.const I d 4 1))))).weaken ?_,?_,rfl⟩
  · have := halve_cost (n := n) le_rfl
    have := short (n := n) (i := 2*n) (by omega)
    rw [show bits 1 = 2 from rfl,show bits 2 = 3 from rfl]
    omega
  · constructor <;> simp [d,c,b,a,Frame.put,Function.update]

def label : Cmd := .atom (.storeInt 6 6) ▷ .atom (.intBinary .add 6 6 1)
def labels : Cmd := .loop ⟨.less,6,3⟩ label

structure Prefix (n i : ℕ) (s : Store) : Prop where
  ctrl : Control s n 1 0 i
  empty : s.out = []
  arr : Holds s id i

theorem label_spec (I : Input) (hi : i < n) (h : Prefix n i s) :
    ∃ t, Exec I label s t (6*cap n+2) ∧ Prefix n (i+1) t := by
  have hc := h.ctrl
  have he := Exec.store I s 6 6 i hc.index
  rw [hc.index] at he
  have hf := Exec.binary I (s.write i i) .add 6 6 1 (by simp)
  have he₆ : (s.write i i).reg 6 = i := hc.index
  have he₁ : (s.write i i).reg 1 = ((1:ℕ):ℤ) := hc.one
  rw [he₆,he₁,add_price,show evaluateInt .add i (1:ℕ) = ↑(i+1:ℕ) by simp [evaluateInt]] at hf
  refine ⟨_,(he.seq hf).weaken ?_,?_,h.empty,?_⟩
  · have := short (n := n) (i := i) (by omega)
    have := short (n := n) (i := i+1) (by omega)
    have := short (n := n) (i := 1) (by omega)
    omega
  · constructor <;> simp [Frame.put,Frame.write,Function.update,hc.zero,hc.one,hc.two,
      hc.count,hc.half,hc.stride]
  · intro j hj
    by_cases hj' : j = i
    · simp [hj',Frame.put,Frame.write]
    · simpa [Frame.put,Frame.write,Function.update,hj'] using h.arr j (by omega)

def labelsCost (n : ℕ) := (n+1)*(2*cap n+2) + n*(6*cap n+2)

theorem labels_spec (I : Input) (hc : Control s n 1 0 0) (ho : s.out = []) :
    ∃ t, Exec I labels s t (labelsCost n) ∧ Prefix n n t := by
  have hh : Prefix n 0 s := ⟨hc,ho,by intro j hj;omega⟩
  have test (i : ℕ) (hi : i ≤ n) (u : Store) (hu : Prefix n i u) :
      ((Test.mk .less 6 3).eval u = true ↔ i < n) ∧ (Test.mk .less 6 3).cost u ≤ 2*cap n+1 := by
    have ht := counter_test hi hu.ctrl.index hu.ctrl.count
    exact ⟨ht.1,ht.2.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (short (by omega))) _)⟩
  obtain ⟨t,he,ht⟩ := iterate (Prefix n) (fun _ => 6*cap n+2) test
    (fun _ hi _ h => label_spec I hi h) hh
  exact ⟨t,by simpa only [labelsCost,labels,sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using he,ht⟩

end DSA.RAM.Sorting
