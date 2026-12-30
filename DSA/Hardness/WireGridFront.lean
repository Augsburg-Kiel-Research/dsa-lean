/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridFrontParameters
public import DSA.Hardness.WireGridFrontMiddle
public import DSA.Hardness.GridOutputFormula

@[expose] public section

/-!
# Printing both logarithmic grids around a supplied test list

The last slot of the test list fixes when columns can disappear.
The small and large grids share all timing logic and differ in
wall height, terminal unit, and the supplied test list.
-/

namespace DSA.Hardness.Wire.Array
open Turing.MultiTapeTM ComputableInPolyTime
open Triples
open Triples.GridPadding (side bits rows extra scale)

def grid (d a b T : ℕ) (l : List Job) : List Job :=
  border d a (8*d+1+T) (core d a (gridMiddle d b T l))

theorem grid_ok {I : Type} {S : Prefix I} {l : List Job} {d a b : ℕ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (he : 7*b*3^d = 2*a)
    (hs : Prints (job S) l) :
    Prints (job (Grid.tape hd ha (Grid.data hb he S))) (grid d a b S.T l) := by
  let P := Grid.data hb he S
  have middle := middle_ok d hb hs
  have h := border_ok hd ha P (core_ok P middle (middle_stop d hb S))
  rw [Grid.middle_time] at h
  exact h

def smallGrid (M T : ℕ) (l : List Job) : List Job :=
  grid (side M) (42*3^side M) 12 T l

def largeGrid (M T : ℕ) (l : List Job) : List Job :=
  grid (side M) (420*bits M*3^side M) (120*bits M) T l

variable {M V : ℕ} {l : List Job}

theorem smallGrid_ok (F : Formula M V) (hM : 0 < M)
    (hs : Prints (job ((GridPadding.scale hM).smallTests
      (values (extra M) F) (witnesses (extra M) F))) l) :
    Prints (job (GridPadding.smallOutput F hM)) (smallGrid M
      ((GridPadding.scale hM).smallTests (values (extra M) F) (witnesses (extra M) F)).T l) :=
  grid_ok (scale hM).pos (scale hM).small_pos (by decide : 0 < 12)
    (scale hM).small_width hs

theorem largeGrid_ok (F : Formula M V) (hM : 0 < M)
    (hs : Prints (job ((GridPadding.scale hM).largeTests
      (values (extra M) F) (witnesses (extra M) F))) l) :
    Prints (job (GridPadding.largeOutput F hM)) (largeGrid M
      ((GridPadding.scale hM).largeTests (values (extra M) F) (witnesses (extra M) F)).T l) :=
  grid_ok (scale hM).pos (scale hM).large_pos (scale hM).unit_pos
    (scale hM).large_width hs

section
variable {α : Type} {e : α ↪ List Bool} {d a b M T : α → ℕ} {l : α → List Job}

theorem poly_grid (hd : ComputableInPolyTime d e encUnary)
    (htree : ComputableInPolyTime (fun x => 3^d x) e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => grid (d x) (a x) (b x) (T x) (l x)) e (encList encJob) :=
  poly_border hd ha (unary_add' (unary_add' (unary_mul' (const 8) hd) (const 1)) hT)
    (poly_core hd ha (poly_gridMiddle hd htree hb hT hl))

theorem poly_smallGrid (hM : ComputableInPolyTime M e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => smallGrid (M x) (T x) (l x)) e (encList encJob) := by
  have ht := GridPadding.poly_tree.comp hM
  exact poly_grid (GridPadding.poly_side.comp hM) ht
    (unary_mul' (const 42) ht) (const 12) hT hl

theorem poly_largeGrid (hM : ComputableInPolyTime M e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => largeGrid (M x) (T x) (l x)) e (encList encJob) := by
  have ht := GridPadding.poly_tree.comp hM
  have hL := GridPadding.poly_bits.comp hM
  exact poly_grid (GridPadding.poly_side.comp hM) ht
    (unary_mul' (unary_mul' (const 420) hL) ht) (unary_mul' (const 120) hL) hT hl

end
end DSA.Hardness.Wire.Array
