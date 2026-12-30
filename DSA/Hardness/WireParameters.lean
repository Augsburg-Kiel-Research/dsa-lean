/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Basic
public import DSA.Hardness.WirePlanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

open Triples.Basic

/-- All sizes used in the two parts of the reduction are unary.
Exponential operations occur only at bounded logarithmic ranks. -/
@[fun_prop]
theorem poly_depth : ComputableInPolyTime depth encUnary encUnary := by
  polytime [depth]

@[fun_prop]
theorem poly_tree : ComputableInPolyTime (fun M => 3^depth M) encUnary encUnary := by
  polytime [depth]

@[fun_prop]
theorem poly_extra : ComputableInPolyTime extra encUnary encUnary := by
  have ht := poly_tree
  polytime [extra]

@[fun_prop]
theorem poly_rows : ComputableInPolyTime rows encUnary encUnary := by
  polytime [rows]

@[fun_prop]
theorem poly_bits : ComputableInPolyTime bits encUnary encUnary := by
  polytime [bits]

@[fun_prop]
theorem poly_start : ComputableInPolyTime start encUnary encUnary := by
  polytime [start]

@[fun_prop]
theorem poly_peak : ComputableInPolyTime peak encUnary encUnary := by
  polytime [peak]

def firstSize (M : ℕ) := 3^start M
def roots (M : ℕ) := (firstSize M-1)/2
def leaves (M : ℕ) := 3^depth M / firstSize M
def unitHeight (M : ℕ) := 120*bits M
def endSlot (M : ℕ) := 5*roots M + 8*(depth M-start M)

@[fun_prop]
theorem poly_firstSize : ComputableInPolyTime firstSize encUnary encUnary := by
  have eq : firstSize = fun M =>
      if 1 ≤ Nat.clog 3 (bits M) then 3^Nat.clog 3 (bits M) else 3 := by
    funext M
    unfold firstSize start
    split
    · next h => rw [max_eq_right h]
    · next h => rw [max_eq_left (by omega),pow_one]
  rw [eq]
  polytime

@[fun_prop]
theorem poly_roots : ComputableInPolyTime roots encUnary encUnary := by
  polytime [roots]

@[fun_prop]
theorem poly_leaves : ComputableInPolyTime leaves encUnary encUnary := by
  have ht := poly_tree
  polytime [leaves]

@[fun_prop]
theorem poly_unitHeight : ComputableInPolyTime unitHeight encUnary encUnary := by
  polytime [unitHeight]

@[fun_prop]
theorem poly_endSlot : ComputableInPolyTime endSlot encUnary encUnary := by
  polytime [endSlot]

theorem leaves_eq {M : ℕ} (hM : 0 < M) : leaves M = 3^(depth M-start M) := by
  have le : start M ≤ depth M := (scale hM).levels.1
  unfold leaves firstSize
  exact Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← pow_add,Nat.sub_add_cancel le])

theorem endSlot_eq {M : ℕ} (hM : 0 < M) :
    endSlot M = (scale hM).front.P.T := (scale hM).spec.time.symm

end DSA.Hardness.Wire
