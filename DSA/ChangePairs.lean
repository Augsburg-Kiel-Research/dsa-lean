/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeDisjoint
public import DSA.PivotTape

@[expose] public section

/-!
# Computing the disjoint intersection parameter

Each record contains the start, the end and one bit indicating the
small class. The list consists just of the small and medium requests.
An edge records a nonempty intersection between the two classes.
-/
namespace DSA.Batch.Change.Intersections
open Machine

abbrev Record := ℚ × ℚ × Bool
abbrev Pair := Record × Record

def seen (t : ℚ) (i : Record) := decide (i.1 ≤ t ∧ t < i.2.1)

def visible (p : ℚ × ℚ) (i : Record) := seen p.1 i || seen p.2 i

def keep (p : ℚ × ℚ) (e : Pair) :=
  visible p e.1 && visible p e.2 && decide (e.1.1 < e.2.2.1 ∧ e.2.1 < e.1.2.1) &&
    !(e.1.2.2 == e.2.2.2)

def interval (e : Pair) : Machine.Row :=
  (max e.1.1 e.2.1,min e.1.2.1 e.2.2.1,1)

def rowsAt (xs : List Record) (p : ℚ × ℚ) :=
  ((xs.product xs).filter (keep p)).map interval

def value (xs : List Record) (p : ℚ × ℚ) :=
  (Project.Pivot.select (rowsAt xs p) 0).length

def times (xs : List Record) :=
  let ts := xs.map Prod.fst
  ts.product ts

def compute (xs : List Record) := ((times xs).map (value xs)).foldl max 0

end DSA.Batch.Change.Intersections
