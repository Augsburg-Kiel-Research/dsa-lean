/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinPathTime
public import DSA.Hardness.WireTwinPathLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-!
# A polynomial-time address query

Only three report pairs and three inverse destinations are needed for
each coordinate table. The choice of the issuing step is a single
list lookup, followed by division and remainder modulo two.
-/

namespace DSA.Hardness.Wire.Twin
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {a x y n j L U : α → ℕ}
    {f : α → Reports} {back : α → Back}

section
variable (hL : ComputableInPolyTime L e encUnary) (hU : ComputableInPolyTime U e encUnary)
    (hf : ∀ g, ComputableInPolyTime (fun z : α × ℕ => f z.1 g z.2)
      (encProd e encUnary) Code.encPair)
    (hb : ∀ g, ComputableInPolyTime (fun z : α × ℕ => back z.1 g z.2)
      (encProd e encUnary) encUnary)
include hL hU hf hb

theorem poly_points (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun z => points (L z) (U z) (f z) (back z) (a z) (x z) (y z))
      e encPoints := by
  have data (g : ℕ) : ComputableInPolyTime (fun z => f z g (x z)) e Code.encPair :=
    (hf g).comp (id'.prod hx)
  have route (g : ℕ) : ComputableInPolyTime (fun z => back z g (y z)) e encUnary :=
    (hb g).comp (id'.prod hy)
  have room (g : ℕ) := poly_home ha hy (route g) (route g)
  have p (g : ℕ) := poly_phase hL hU ha (room g) hx (data g).fst' (data g).snd'
  have pair {l r : α → List Point} (hl : ComputableInPolyTime l e encPoints)
      (hr : ComputableInPolyTime r e encPoints) :
      ComputableInPolyTime (fun z => l z ++ r z) e encPoints :=
    (listAppend Code.encPair).comp (hl.prod hr)
  have init : ComputableInPolyTime (fun z =>
      (List.range 8).map (fun n => (home (a z) (y z) (back z 0 (y z)) (back z 0 (y z)),
        first (U z) (a z) n))) e encPoints :=
    listTabulate (const 8) (((room 0).comp (fst _ _)).prod
      (poly_first (hU.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _)))
  have start := poly_enter hL hU ha (room 0) hx (const 1) (const 0)
  have phase₀ := pair (pair start (p 0)) (poly_sync hU ha hy (route 0) (route 1))
  have phase₁ := pair (pair phase₀ (p 1)) (poly_sync hU ha hy (route 1) (route 2))
  have finish := poly_leave hL hU ha (room 2) hx (const 1) (const 0)
  exact pair init (pair (pair phase₁ (p 2)) finish)

theorem poly_atStep (hn : ComputableInPolyTime n e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hx : ComputableInPolyTime x e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => atStep (L z) (U z) (f z) (back z) (n z) (a z) (x z) (j z))
      e Code.encPair :=
  listGetDWithInput (poly_points (f := f) (back := back) hL hU hf hb ha hx (unary_add' hj (unary_mul' (const 2) hx)))
    hn (0,0)

theorem poly_bottom (hn : ComputableInPolyTime n e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hx : ComputableInPolyTime x e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun z => bottom (L z) (U z) (f z) (back z) (n z) (a z) (x z) (j z))
      e encUnary := by
  have pos := poly_atStep (f := f) (back := back) hL hU hf hb hn ha hx hj
  have width := unary_mul' (const 4) hU
  have room := unary_div' pos.fst' (const 2)
  have side := unary_mod' pos.fst' (const 2)
  exact unary_add' (unary_mul' (unary_mul' (const 2) room) (unary_mul' (const 2) width))
    (unary_add' (unary_mul' side width) pos.snd')

/-- The uncurried query for the job-list printer. -/
theorem poly_bottom_keys :
    ComputableInPolyTime (fun z : α × ℕ × ℕ × ℕ × ℕ =>
      bottom (L z.1) (U z.1) (f z.1) (back z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (encProd e (encProd encUnary encJob)) encUnary := by
  let key := encProd encUnary encJob
  have prm := fst e key
  have args := snd e key
  have ext := fst (encProd e key) encUnary
  have draw := ext.fst'.prod (snd (encProd e key) encUnary)
  have out := poly_bottom (f := fun z : α × ℕ × ℕ × ℕ × ℕ => f z.1)
    (back := fun z : α × ℕ × ℕ × ℕ × ℕ => back z.1)
    (hL.comp prm) (hU.comp prm)
    (fun g => (hf g).comp draw) (fun g => (hb g).comp draw)
    args.fst' args.snd'.fst' args.snd'.snd'.fst' args.snd'.snd'.snd'
  simp only [Function.comp_def] at out
  exact out

end
end DSA.Hardness.Wire.Twin
