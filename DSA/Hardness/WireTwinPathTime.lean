/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinPath
public import DSA.Hardness.WirePlanTime
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial time for the coordinate rows

All entries use unary arithmetic and rank or report bits. None of the
loops require a permutation or a frame as an encoded parameter.
-/

namespace DSA.Hardness.Wire.Twin
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encPoints := encList Code.encPair

variable {α : Type} {e : α ↪ List Bool} {a b c g h i j n r x y z L U : α → ℕ}

@[fun_prop]
theorem poly_home
    (ha : ComputableInPolyTime a e encUnary)
    (hy : ComputableInPolyTime y e encUnary)
    (hg : ComputableInPolyTime g e encUnary)
    (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun t => home (a t) (y t) (g t) (h t))
      e encUnary := by
  polytime [home]

@[fun_prop]
theorem poly_first
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun t => first (U t) (a t) (n t))
      e encUnary := by
  polytime [first]

@[fun_prop]
theorem poly_slide
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary)
    (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => slide (U t) (a t) (b t) (c t) (i t) (j t))
      e encUnary := by
  polytime [slide]

@[fun_prop]
theorem poly_test
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary)
    (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => test (U t) (a t) (r t) (b t) (c t) (i t) (j t))
      e encPoints := by
  polytime [test]

@[fun_prop]
theorem poly_enter
    (hL : ComputableInPolyTime L e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun t => enter (L t) (U t) (a t) (r t) (x t) (b t) (c t))
      e encPoints := by
  polytime [enter]

@[fun_prop]
theorem poly_leave
    (hL : ComputableInPolyTime L e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun t => leave (L t) (U t) (a t) (r t) (x t) (b t) (c t))
      e encPoints := by
  polytime [leave]

@[fun_prop]
theorem poly_both
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (hy : ComputableInPolyTime y e encUnary)
    (hz : ComputableInPolyTime z e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => both (U t) (a t) (r t) (y t) (z t) (j t))
      e encPoints := by
  polytime [both]

@[fun_prop]
theorem poly_phase
    (hL : ComputableInPolyTime L e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hr : ComputableInPolyTime r e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hy : ComputableInPolyTime y e encUnary)
    (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun t => phase (L t) (U t) (a t) (r t) (x t) (y t) (z t))
      e encPoints := by
  polytime [phase]

@[fun_prop]
theorem poly_sync
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hy : ComputableInPolyTime y e encUnary)
    (hg : ComputableInPolyTime g e encUnary)
    (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun t => sync (U t) (a t) (y t) (g t) (h t))
      e encPoints := by
  polytime [sync]

end DSA.Hardness.Wire.Twin
