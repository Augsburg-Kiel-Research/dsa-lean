/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTapeCost
public import DSA.SweepMenuIndices

@[expose] public section

/-!
# Generating every address choice from a list of object records

The ranges are bounded by the generated tape allowance. All arithmetic
defining a cell uses its exact rational endpoints. A menu entry records
eligibility, sharing, the two endpoints, and the budget if shared.
-/
namespace DSA.Machine.SweepTape
open DSA.Parameters DSA.Reserve.Scales

abbrev Face := Bool × Bool × ℚ × ℚ × ℚ
abbrev InputRows := ℕ × ℕ × List Row

def extra (D : ℕ) (h : ℚ) : Face :=
  (decide (h < band (base D) 0),true,Address.main D,Address.height D,Address.overflow D)

def ordinary (D j i : ℕ) (h : ℚ) : Face :=
  let v := w (base D) j
  let lo := (i:ℚ)*v
  (decide (h ≤ β (base D)*v),true,Address.main D*lo,Address.main D*(lo+v),(1+error D)*v)

def reservation (D i k : ℕ) (h : ℚ) : Face :=
  let lo := (i:ℚ)*w (base D) (D+1)
  let hi := (k:ℚ)*w (base D) (D+1)
  (decide (band (base D) (D+1) ≤ h) && decide (lo + h ≤ hi),false,
    Address.main D*lo,Address.main D*hi,0)

def slots (pad D j : ℕ) := List.range (min pad (count (base D) j))

def cutList (pad D : ℕ) := List.range (min pad (count (base D) (D+1)) + 1)

def grids (pad D : ℕ) (h : ℚ) :=
  extra D h :: (List.range (D+2)).flatMap fun j =>
    (slots pad D j).map fun i => ordinary D j i h

def privates (pad D : ℕ) (h : ℚ) :=
  (cutList pad D).flatMap fun i =>
    (cutList pad D).map fun k => reservation D i k h

def placeOf (p : Face × ℕ) : Place :=
  (p.2,p.1.1,p.1.2.2.1,p.1.2.2.2.1,if p.1.2.1 then p.2+1 else 0)

def boundOf (p : Face × ℕ) : Bound := (p.2+1,p.1.2.2.2.2)

def options (pad D : ℕ) (h : ℚ) : List Place :=
  ((grids pad D h ++ privates pad D h).zipIdx).map placeOf

def offer (pad D : ℕ) (p : Row × ℕ) : Bundle :=
  ((p.2,p.1),options pad D p.1.2.2)

def build (p : InputRows) : Payload :=
  (((grids p.1 p.2.1 0).zipIdx).map boundOf,p.2.2.zipIdx.map (offer p.1 p.2.1))

end DSA.Machine.SweepTape
