/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSortInput

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

def fetch (r p q : Reg) : Cmd :=
  .atom (.intBinary .add 17 r r) ▷ .atom (.inputWord p 17) ▷
  .atom (.intBinary .add 17 17 1) ▷ .atom (.inputWord q 17)

def fetchCost (v : Key) (n i : ℕ) := 10*(cap n+1)+2*weight v i

theorem fetch_key (h : Packed I v n) (hi : i < n) (r p q : Reg)
    (hr : s.reg r = i) (h₁ : s.reg 1 = 1) (hl : 1 < l) (hp : l ≤ p.val)
    (hq : l ≤ q.val) (hp' : p.val < 17) (hne : p ≠ q) :
    ∃ t, Exec I (fetch r p q) s t (fetchCost v n i) ∧ Same l s t ∧
      t.reg p = (v i).num ∧ t.reg q = ((v i).den:ℤ) := by
  let a := s.put 17 (2*i:ℕ)
  let b := a.put p (v i).num
  let c := b.put 17 (2*i+1:ℕ)
  have he := Exec.binary I s .add 17 r r (by simp)
  have h₂ : evaluateInt .add i i = (↑(2*i:ℕ):ℤ) := by simp [evaluateInt,two_mul]
  rw [hr,h₂] at he
  have ha := Exec.read I a p 17 (2*i) (by simp [a,Frame.put]) (by rw [h.size];omega)
  rw [h.num] at ha
  have hs : Same l s b :=
    ((Same.refl l s).put 17 _ (by change l ≤ 17; omega)).put p _ hp
  have hb := Exec.binary I b .add 17 17 1 (by simp)
  have hn : (17:Reg) ≠ p := by intro e; rw [← e] at hp'; exact (lt_irrefl 17) hp'
  have hb' : b.reg 17 = ↑(2*i:ℕ) := by simp [b,a,Frame.put,Function.update,hn]
  rw [hb',hs.reg 1 hl,h₁,
    show evaluateInt .add (2*i:ℕ) 1 = ↑(2*i+1:ℕ) by simp [evaluateInt]] at hb
  have hc := Exec.read I c q 17 (2*i+1) (by simp [c,Frame.put]) (by rw [h.size];omega)
  rw [h.den] at hc
  refine ⟨_,(he.seq (ha.seq (hb.seq hc))).weaken ?_,?_,?_,?_⟩
  · have hh : price .add (2*i:ℕ) 1 = bits (2*i:ℕ) + 2 + bits (2*i+1:ℕ) := by
      change bits (2*i:ℕ) + bits 1 + bits (((2*i:ℕ):ℤ)+1) = _
      rw [Nat.cast_add,Nat.cast_one]
      rfl
    rw [add_price,← two_mul i,hh,fetchCost,weight]
    have := short (n := n) (i := i) (by omega)
    have := short (n := n) (i := 2*i) (by omega)
    have := short (n := n) (i := 2*i+1) (by omega)
    omega
  · exact (hs.put 17 _ (by change l ≤ 17;omega)).put q _ hq
  · simp [c,b,Frame.put,Function.update,hne,Ne.symm hn]
  · simp [Frame.put]

end DSA.RAM.Sorting
