/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMColumns

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

/-- Members of each group occur consecutively, in their list order.
The second component is a one-based group number, the third a zero-based row. -/
def unitCode : ℕ → Box.Fast.Located ℕ → List ℕ
  | _, [] => []
  | a, g::gs => (g.flatMap fun p => [p.1,a,p.2]) ++ unitCode (a+1) gs

def unitWork (i : ℕ) := (135 ≤ i ∧ i ≤ 190) ∨ i = 255
def unitRate (W b s : ℕ) := (W.size+2)^8 * 2^100 * b^10 * s^20

structure UnitArgs (B W n b s : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ)
    (xs : List ℕ) (m : Mem) : Prop extends Input B W n X l r m where
  rows : m 132 = b
  strips : m 133 = s
  items : Vector m 134 xs
  labelsOK : Labels n xs
  nodup : xs.Nodup
  rowsPos : 0 < b
  stripsPos : 0 < s
  enough : 10 + 10*xs.length + Box.Fast.rowCount b s xs.length + b*s*s ≤ W
  wide : W^8 ≤ B

def UnitAnswer (b s : ℕ) (X : Instance ℕ) (xs : List ℕ) (t : Mem) :=
  ∃ ps : Box.Fast.Located ℕ, Box.Fast.LocatedCorrect X b ps ∧
    Box.UnitBoxes X b s xs (Box.Fast.groups ps) ∧ Vector t 135 (unitCode 1 ps) ∧
    t 136 = ps.length

def UnitKernel (c : Cmd) : Prop :=
  ∀ {B W n b s X l r xs m}, UnitArgs B W n b s X l r xs m → ∀ I : Words,
    Produces B I c m (unitRate W b s * (xs.length+1)) unitWork (UnitAnswer b s X xs)

end DSA.RAM.UnitHeap
