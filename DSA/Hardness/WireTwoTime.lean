/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwoPlan
public import DSA.Hardness.WirePlanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace TwoCode
open Ranks
open Code (encPair)

variable {α : Type} {e : α ↪ List Bool} {L m q U a x y z b c i j : α → ℕ}

@[fun_prop]
theorem poly_first (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => first (U t) (a t) (i t))
      e encPulse := by
  have table : ComputableInPolyTime initEntry
      (encProd (encFinite (Fin 4)) (encFinite (Fin 17))) (encProd encBool encUnary) :=
    .of_finite _
  have role := (unary_finMod (by decide : 0 < 4) (encFinite (Fin 4))).comp ha
  have step := (unary_finMod (by decide : 0 < 17) (encFinite (Fin 17))).comp hi
  have row := table.comp (role.prod step)
  exact (const 1).prod (row.fst'.prod ((const 0).prod (unary_add' hU row.snd')))

@[fun_prop]
theorem poly_six (hm : ComputableInPolyTime m e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary)
    (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => six (m t) (U t) (a t) (x t) (b t) (c t) (i t) (j t))
      e encLine := by
  polytime [six]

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

variable {f : α → ℕ → ℕ → ℕ × ℕ}

theorem poly_run (hL : ComputableInPolyTime L e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hq : ComputableInPolyTime q e encUnary)
    (hU : ComputableInPolyTime U e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (hx : ComputableInPolyTime x e encUnary)
    (hf : ∀ g, ComputableInPolyTime (fun z : α × ℕ => f z.1 g z.2) (encProd e encUnary) encPair) :
    ComputableInPolyTime (fun z => run (L z) (m z) (q z) (U z) (a z) (x z)
      (fun g => f z g (x z))) e encLine := by
  have data (g : ℕ) : ComputableInPolyTime (fun z => f z g (x z)) e encPair :=
    (hf g).comp (id'.prod hx)
  have p (g : ℕ) := poly_phase hL hm hU ha hx (data g).fst' (data g).snd'
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  polytime [run]

theorem poly_plan (hL : ComputableInPolyTime L e encUnary)
    (hm : ComputableInPolyTime m e encUnary) (hq : ComputableInPolyTime q e encUnary)
    (hU : ComputableInPolyTime U e encUnary)
    (hf : ∀ g, ComputableInPolyTime (fun z : α × ℕ => f z.1 g z.2) (encProd e encUnary) encPair) :
    ComputableInPolyTime (fun z : α × ℕ × ℕ =>
      plan (L z.1) (m z.1) (q z.1) (U z.1) (f z.1) z.2.1 z.2.2)
      (encProd e encPair) encLine := by
  let e' := encProd e encPair
  have prm := fst e encPair
  have u := hU.comp prm
  have role := (snd e encPair).fst'
  have rank := (snd e encPair).snd'
  have hp := poly_run (f := fun z : α × ℕ × ℕ => f z.1)
    (hL.comp prm) (hm.comp prm) (hq.comp prm) u role rank
    (fun g => (hf g).comp (((fst e' encUnary).fst').prod (snd e' encUnary)))
  have init : ComputableInPolyTime (fun z : α × ℕ × ℕ =>
      (List.range 17).map (first (U z.1) z.2.1)) e' encLine := by
    exact listTabulate (const 17)
      (poly_first (u.comp (fst _ _)) (role.comp (fst _ _)) (snd _ _))
  exact (listAppend encPulse).comp (init.prod hp)

end TwoCode

end DSA.Hardness.Wire
