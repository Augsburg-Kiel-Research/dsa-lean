/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiLift

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Box
variable {B W : ℕ}

namespace Data
def fee (D : Data B W) := 1024*(D.n+1)
def bandCost (D : Data B W) := (D.q+W.size+2)^180*(D.n+1)
def columnCost (D : Data B W) := D.fee + (D.J * (D.bandCost + 1) + 1) + D.fee
def allCost (D : Data B W) := D.fee + (2*D.p * (D.columnCost + 1) + 1) +
  (D.fee + sweepCost W D.n + D.fee)
end Data

structure Bounds (D : Data B W) : Prop where
  wide : 8 ≤ W
  space : 2*W ≤ B
  count : 2*D.n ≤ W
  param : 4*D.p ≤ W
  precision : D.s ≤ W
  dyadic : 2^D.J ≤ W
  denominator : D.maxDen ≤ W
  numerator : 2*D.p*D.M*(D.n*D.maxDen + D.maxDen) ≤ B
  resultDen : D.s*D.maxDen ≤ B
  enough : ∀ {k j n}, 2*D.p ≤ k → k < 4*D.p → j < D.J → n ≤ D.n →
    10 + 10*n + Fast.rowCount (Data.rows k j) (D.strips j) n +
      Data.rows k j * D.strips j * D.strips j ≤ W
  call : ∀ {k j}, 2*D.p ≤ k → k < 4*D.p → j < D.J →
    D.fee + (unitRate W (Data.rows k j) (D.strips j) * (D.n+1) +
      (hullCost W (2*D.n) + D.fee)) ≤ D.bandCost
  total : D.allCost ≤ rate D.q W * D.n

end DSA.RAM.UnitHeap.Multi
