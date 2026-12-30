/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSchedule
public import DSA.RAMRestoreCost
public import DSA.RAMSortCost

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

/-! A record is represented by its label. Input words 2*i and
2*i+1 contain the signed numerator and positive denominator of
the key for label i. Comparisons move labels in memory. Long keys
are read only at actual comparisons.

Registers 0,1,2 are constants. Registers 3,4,5,6 hold the record
count, half the block width, current stride and scan index.
Registers 7 and 8 hold addresses in the working array.
Registers 9 and 10 hold the corresponding labels. -/

abbrev Reg := Fin 20
abbrev Store := Frame 20
abbrev Cmd := Block 20
abbrev Key := ℕ → ℚ
abbrev Table := ℕ → ℕ

def input (v : Key) (n : ℕ) :=
  Array.ofFn fun i : Fin (2*n) => if i.val%2 = 0 then (v (i.val/2)).num else ((v (i.val/2)).den:ℤ)

structure Packed (I : Input) (v : Key) (n : ℕ) : Prop where
  size : I.size = 2*n
  num : ∀ i, ∀ h : 2*i < I.size, I[2*i] = (v i).num
  den : ∀ i, ∀ h : 2*i+1 < I.size, I[2*i+1] = ((v i).den:ℤ)

theorem packed (v : Key) (n : ℕ) : Packed (input v n) v n := by
  constructor
  · simp [input]
  · intro i hi
    simp [input]
  · intro i hi
    simp only [input,Array.getElem_ofFn]
    rw [show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega]
    rfl

def cap (n : ℕ) := bits (2*n+2:ℕ)
def logCost (n L : ℕ) := ((3*(cap n+L)).log2+1)^2
def volume (v : Key) (x : Table) (n : ℕ) := ∑ i ∈ Finset.range n, weight v (x i)
def TableOK (x : Table) (n : ℕ) := ∀ i < n, x i < n
def Holds (s : Store) (x : Table) (n : ℕ) := ∀ i < n, s.mem i = (x i:ℤ)

structure Same (l : ℕ) (s t : Store) : Prop where
  reg : ∀ j : Reg, j.val < l → t.reg j = s.reg j
  mem : t.mem = s.mem
  out : t.out = s.out

variable {l m n i j L : ℕ} {s t u : Store}

theorem Same.refl (l : ℕ) (s : Store) : Same l s s :=
  ⟨fun _ _ => rfl,rfl,rfl⟩

theorem Same.trans (h : Same l s t) (h' : Same l t u) : Same l s u :=
  ⟨fun i hi => (h'.reg i hi).trans (h.reg i hi),h'.mem.trans h.mem,h'.out.trans h.out⟩

theorem Same.mono (h : Same l s t) (hle : m ≤ l) : Same m s t :=
  ⟨fun i hi => h.reg i (hi.trans_le hle),h.mem,h.out⟩

theorem Same.put (h : Same l s t) (j : Reg) (a : ℤ) (hj : l ≤ j.val) :
    Same l s (t.put j a) := by
  refine ⟨fun i hi => ?_,h.mem,h.out⟩
  have hn : i ≠ j := fun e => (ne_of_lt (hi.trans_le hj)) (congrArg Fin.val e)
  simpa [Frame.put,Function.update,hn] using h.reg i hi

theorem short (hi : i ≤ 2*n+2) : bits i ≤ cap n := by
  simpa only [cap,bits,Int.natAbs_natCast] using Nat.succ_le_succ (Nat.size_le_size hi)

theorem log_pos (n L : ℕ) : 0 < logCost n L := Nat.pow_pos (Nat.succ_pos _)

theorem add_price (i j : ℕ) :
    price .add i j = bits i + bits j + bits (i+j:ℕ) := by
  rw [price,evaluateInt,Nat.cast_add]

end DSA.RAM.Sorting
