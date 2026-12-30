/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRun

@[expose] public section

namespace DSA.RAM

variable {k : ℕ}

def Frame.put (s : Frame k) (r : Fin k) (z : ℤ) := {s with reg := Function.update s.reg r z}
def Frame.write (s : Frame k) (a : ℕ) (z : ℤ) := {s with mem := Function.update s.mem a z}
def Frame.send (s : Frame k) (z : ℤ) := {s with out := z :: s.out}

namespace Block

scoped infixr:57 " ▷ " => DSA.RAM.Block.seq

namespace Exec
variable (I : Input) (s : Frame k)

theorem const (r : Fin k) (z : ℤ) :
    Exec I (.atom (.intConst r z)) s (s.put r z) (2*bits z+1) :=
  atom rfl rfl

theorem move (r a : Fin k) :
    Exec I (.atom (.intMove r a)) s (s.put r (s.reg a)) (2*bits (s.reg a)+1) :=
  atom rfl rfl

theorem binary (op : IntOperation) (r a b : Fin k)
    (h : (op = .div ∨ op = .mod) → s.reg b ≠ 0) :
    Exec I (.atom (.intBinary op r a b)) s (s.put r (evaluateInt op (s.reg a) (s.reg b)))
      (price op (s.reg a) (s.reg b)+1) := by
  have hn : ¬((op = .div ∨ op = .mod) ∧ s.reg b = 0) := fun he => h he.1 he.2
  have he : effect I s (.intBinary op r a b) =
      setInt {s.state with pc := 1} r (evaluateInt op (s.reg a) (s.reg b)) := by
    simp [effect,execute,Frame.state,hn]
  have ha := atom (i := .intBinary op r a b) (I := I) (s := s) rfl (by rw [he]; rfl)
  rw [he] at ha
  exact ha

theorem size (r a : Fin k) :
    Exec I (.atom (.bitLength r a)) s (s.put r (s.reg a).natAbs.size)
      (bits (s.reg a) + bits (s.reg a).natAbs.size + 1) :=
  atom rfl rfl

theorem length (r : Fin k) :
    Exec I (.atom (.inputSize r)) s (s.put r I.size) (bits I.size+1) :=
  atom rfl rfl

theorem read (r a : Fin k) (j : ℕ) (hj : s.reg a = j) (h : j < I.size) :
    Exec I (.atom (.inputWord r a)) s (s.put r I[j]) (bits j+2*bits I[j]+1) := by
  have he : effect I s (.inputWord r a) = setInt {s.state with pc := 1} r I[j] := by
    simp [effect,execute,Frame.state,hj,h]
  have ha := atom (i := .inputWord r a) (I := I) (s := s) rfl (by rw [he]; rfl)
  rw [he] at ha
  simpa only [instructionCost,payload,Frame.state,hj,Int.toNat_natCast,
    Array.getElem?_eq_getElem h,Option.getD_some] using! ha

theorem load (r a : Fin k) (j : ℕ) (hj : s.reg a = j) :
    Exec I (.atom (.loadInt r a)) s (s.put r (s.mem j)) (bits j+2*bits (s.mem j)+1) := by
  have ha := atom (i := .loadInt r a) (I := I) (s := s) rfl
    (by simp [effect,execute,Frame.state,hj,addressOf,setInt])
  simpa only [effect,execute,Frame.state,hj,addressOf,Int.natCast_nonneg,↓reduceIte,
    Int.toNat_natCast,instructionCost,payload] using! ha

theorem store (a r : Fin k) (j : ℕ) (hj : s.reg a = j) :
    Exec I (.atom (.storeInt a r)) s (s.write j (s.reg r)) (bits j+2*bits (s.reg r)+1) := by
  have ha := atom (i := .storeInt a r) (I := I) (s := s) rfl
    (by simp [effect,execute,Frame.state,hj,addressOf])
  simpa only [effect,execute,Frame.state,hj,addressOf,Int.natCast_nonneg,↓reduceIte,
    Int.toNat_natCast,instructionCost,payload] using! ha

theorem emit (a : Fin k) :
    Exec I (.atom (.emit a)) s (s.send (s.reg a)) (2*bits (s.reg a)+1) :=
  atom rfl rfl

end Exec
end Block
end DSA.RAM
