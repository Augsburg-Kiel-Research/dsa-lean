/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireClock
public import DSA.Hardness.WireActions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace Code
open Ranks

variable {α : Type} {e : α ↪ List Bool} {L m q U a x y z b c i j : α → ℕ}

@[fun_prop]
theorem poly_digit (hx : ComputableInPolyTime x e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => digit (x t) (i t)) e encUnary := by
  have eq : (fun t => digit (x t) (i t)) =
      (fun t => if (x t).testBit (i t) then 1 else 0) := by
    funext t
    rw [Nat.testBit_eq_decide_div_mod_eq,digit]
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [eq]
  have := unary_testBit' hx hi
  polytime

@[fun_prop]
theorem poly_tick (hm : ComputableInPolyTime m e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => tick (m t) (a t) (x t) (b t) (i t)) e encPulse := by
  polytime [tick]

@[fun_prop]
theorem poly_change (hq : ComputableInPolyTime q e encUnary)
    (hu : ComputableInPolyTime U e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary) (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun t => change (q t) (U t) (a t) (x t) (b t)) e encPulse := by
  polytime [change,classCode]

@[fun_prop]
theorem poly_first (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => first (U t) (a t) (i t))
      e encPulse := by
  polytime [first]

@[fun_prop]
theorem poly_test (hm : ComputableInPolyTime m e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary)
    (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => test (m t) (U t) (a t) (x t) (b t) (c t) (i t) (j t))
      e encLine := by
  polytime [test]

@[fun_prop]
theorem poly_enter (hL : ComputableInPolyTime L e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun t => enter (L t) (m t) (U t) (a t) (x t) (b t) (c t))
      e encLine := by
  polytime [enter]

@[fun_prop]
theorem poly_leave (hL : ComputableInPolyTime L e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun t => leave (L t) (m t) (U t) (a t) (x t) (b t) (c t))
      e encLine := by
  polytime [leave]

@[fun_prop]
theorem poly_both (hm : ComputableInPolyTime m e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hy : ComputableInPolyTime y e encUnary)
    (hz : ComputableInPolyTime z e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => both (m t) (U t) (a t) (x t) (y t) (z t) (j t))
      e encLine := by
  polytime [both]

@[fun_prop]
theorem poly_phase (hL : ComputableInPolyTime L e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hy : ComputableInPolyTime y e encUnary)
    (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun t => phase (L t) (m t) (U t) (a t) (x t) (y t) (z t))
      e encLine := by
  polytime [phase]

end Code

end DSA.Hardness.Wire
