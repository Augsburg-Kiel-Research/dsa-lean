/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMIteration

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

/-! Write a stream of (address, value) records to random access
memory. The two words of each record are consecutive on input.
The address may differ from the record number. -/

def source (n : ℕ) (a : ℕ → ℕ) (v : ℕ → ℤ) : Input :=
  Array.ofFn fun i : Fin (2*n) => if i.val % 2 = 0 then (a (i.val / 2):ℤ) else v (i.val / 2)

theorem size (n : ℕ) (a : ℕ → ℕ) (v : ℕ → ℤ) : (source n a v).size = 2*n := by
  simp [source]

theorem addr {i : ℕ} (h : i < n) :
    (source n a v)[2*i]'(by rw [size];omega) = (a i:ℤ) := by
  simp [source]

theorem val {i : ℕ} (h : i < n) :
    (source n a v)[2*i+1]'(by rw [size];omega) = v i := by
  simp only [source,Array.getElem_ofFn]
  rw [show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega]
  rfl

def body : Block 5 :=
  .atom (.inputWord 3 0) ▷ .atom (.intBinary .add 0 0 1) ▷
  .atom (.inputWord 4 0) ▷ .atom (.intBinary .add 0 0 1) ▷ .atom (.storeInt 3 4)

def guard : Test 5 := ⟨.less,0,2⟩

def scatter : Block 5 :=
  .atom (.intConst 1 1) ▷ .atom (.inputSize 2) ▷ .loop guard body

structure Inv (n : ℕ) (a : ℕ → ℕ) (v : ℕ → ℤ) (i : ℕ) (s : Frame 5) : Prop where
  loc : s.reg 0 = ↑(2*i:ℕ)
  one : s.reg 1 = 1
  limit : s.reg 2 = ↑(2*n:ℕ)
  sent : s.out = []
  saved : ∀ j < i, s.mem (a j) = v j

def word (n : ℕ) := bits (2*n:ℕ)
def bill (n : ℕ) (v : ℕ → ℤ) (i : ℕ) := 16*(word n+1)+4*bits (v i)

theorem le_word {i : ℕ} (h : i ≤ 2*n) : bits i ≤ word n := by
  simpa only [word,bits,Int.natAbs_natCast] using Nat.succ_le_succ (Nat.size_le_size h)

theorem check {i : ℕ} {s : Frame 5} (hi : i ≤ n) (h : Inv n a v i s) :
    (guard.eval s = true ↔ i < n) ∧ guard.cost s ≤ 2*word n + 1 := by
  have he := counter_test (Nat.mul_le_mul_left 2 hi) h.loc h.limit
  exact ⟨he.1.trans (by omega),he.2⟩

end DSA.RAM.Scatter
