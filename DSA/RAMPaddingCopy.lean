/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSortTime

@[expose] public section

namespace DSA.RAM.Sorting.Padding
open Block Network Finset
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

/-- The scan charges the length of each word when reading and emitting it. -/
def copy : Cmd := .loop ⟨.less,4,3⟩
  (.atom (.inputWord 5 4) ▷ .atom (.emit 5) ▷ .atom (.intBinary .add 4 4 1))

structure Reading (I : Input) (i : ℕ) (s : Store) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  two : s.reg 2 = 2
  count : s.reg 3 = I.size
  index : s.reg 4 = i
  output : s.out.reverse = I.toList.take i

def setup : Cmd :=
  .atom (.intConst 1 1) ▷ .atom (.intConst 2 2) ▷ .atom (.inputSize 3)

theorem setup_spec (I : Input) : ∃ t, Exec I setup {} t (bits I.size+13) ∧ Reading I 0 t := by
  let a : Store := ({} : Store).put 1 1
  let b := a.put 2 2
  refine ⟨_, ((Exec.const I {} 1 1).seq ((Exec.const I a 2 2).seq (Exec.length I b 3))).weaken ?_,?_⟩
  · rw [show bits 1 = 2 from rfl,show bits 2 = 3 from rfl];omega
  · constructor <;> rfl

theorem copy_spec (h : Reading I 0 s) (hn : I.size = 2*n) :
    ∃ t, Exec I copy s t ((2*n+1)*(6*cap n+10)+4*inputLength I) ∧ Reading I I.size t := by
  let f (i : ℕ) := bits (I[i]?.getD 0)
  have he : inputLength I = ∑ i ∈ range I.size, f i := by
    rw [inputLength,← Fin.sum_univ_eq_sum_range,← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [f]
  have hc : bits I.size ≤ cap n := short (by omega)
  suffices hh : ∃ t, Exec I copy s t
      ((I.size+1)*(2*bits I.size+1+1)+∑ i ∈ range I.size, (4*cap n+8+4*f i)) ∧ Reading I I.size t by
    obtain ⟨t,ht,hr⟩ := hh
    refine ⟨_,ht.weaken ?_,hr⟩
    rw [sum_add_distrib,← Finset.mul_sum,← he,sum_const,card_range,smul_eq_mul,← hn]
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1) 1)) _)
    ring_nf
    omega
  apply iterate (Reading I) _ _ _ h
  · intro i hi x hx
    exact counter_test hi hx.index hx.count
  · intro i hi x hx
    let a := x.put 5 I[i]
    let b := a.send I[i]
    have ha := Exec.read I x 5 4 i hx.index hi
    have hb := Exec.emit I a 5
    rw [show a.reg 5 = I[i] by simp [a,Frame.put]] at hb
    have hd := Exec.binary I b .add 4 4 1 (by simp)
    rw [show b.reg 4 = (i:ℤ) by simp [a,b,Frame.send,Frame.put,Function.update,hx.index],
      show b.reg 1 = 1 by simp [a,b,Frame.send,Frame.put,Function.update,hx.one],
      show evaluateInt .add i 1 = ↑(i+1:ℕ) by simp [evaluateInt]] at hd
    refine ⟨_, (ha.seq (hb.seq hd)).weaken ?_,?_⟩
    · simp only [f,Array.getElem?_eq_getElem hi,Option.getD_some,price,evaluateInt]
      have := short (n := n) (i := i) (by omega)
      have := short (n := n) (i := i+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one] at this
      rw [show bits 1 = 2 from rfl]
      omega
    · constructor
      all_goals simp [b,a,Frame.send,Frame.put,Function.update,hx.zero,hx.one,hx.two,
          hx.count,hx.output,List.take_succ_eq_append_getElem (show i < I.toList.length by simpa)]

end DSA.RAM.Sorting.Padding
