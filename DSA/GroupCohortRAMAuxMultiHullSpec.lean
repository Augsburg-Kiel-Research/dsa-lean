/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUnitSpec

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Box

/-- Incoming unit solution, after allocating rows within each group. -/
structure Grouped (B W n b : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ)
    (xs : List ℕ) (ps : Fast.Located ℕ) (m : Mem) : Prop
    extends Input B W n X l r m where
  code : Vector m 135 (unitCode 1 ps)
  countGroups : m 136 = ps.length
  labelsOK : Labels n xs
  nodup : xs.Nodup
  located : Fast.LocatedCorrect X b ps
  nonempty : ∀ g ∈ Fast.groups ps, g ≠ []
  perm : (Fast.groups ps).flatten.Perm xs
  bound : b ≤ W
  wide : W^8 ≤ B
  minWidth : 8 ≤ W

/-- Group hulls and random access to the parent and offset of every child.
The first group has index zero. Ignore cells of labels outside xs. -/
structure Hulls (W : ℕ) (X : Instance ℕ) (xs : List ℕ) (ps : Fast.Located ℕ)
    (Y : Instance ℕ) (l' r' parent row : ℕ → ℕ) : Prop where
  ranked : Recover.Ranked Y l' r'
  cap : ∀ i < ps.length, l' i < W ∧ r' i ≤ W
  active : ∀ i (hi : i < ps.length) t, Y.Active i t ↔
    hull X t (ps[i].map Prod.fst) = true
  index : ∀ a ∈ xs, parent a < ps.length
  member : ∀ a (_ha : a ∈ xs) (i : ℕ) (hi : i < ps.length), parent a = i →
    (a,row a) ∈ ps[i]

def HullOutput (W n : ℕ) (X : Instance ℕ) (xs : List ℕ) (ps : Fast.Located ℕ) (m : Mem) :=
  ∃ Y l' r' parent row, Hulls W X xs ps Y l' r' parent row ∧
    Vector m 137 (fields ps.length l') ∧ Vector m 138 (fields ps.length r') ∧
    Vector m 139 (fields n parent) ∧ Vector m 140 (fields n row)

def hullWork (i : ℕ) := 137 ≤ i ∧ i ≤ 190
def hullCost (W n : ℕ) := 2^30 * (W.size+2)^4 * (n+1)
def HullKernel (c : Cmd) : Prop :=
  ∀ {B W n b X l r xs ps m}, Grouped B W n b X l r xs ps m → ∀ I : Words,
    Produces B I c m (hullCost W n) hullWork (HullOutput W n X xs ps)

end DSA.RAM.UnitHeap.Multi
