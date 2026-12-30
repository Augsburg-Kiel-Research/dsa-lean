/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireActionTime
public import DSA.Hardness.WireTime
public import DSA.Hardness.WirePlan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace Code

variable {α : Type} {e : α ↪ List Bool} {L m q U a x : α → ℕ}
    {f : α → ℕ → ℕ → ℕ × ℕ}

abbrev encPair := encProd encUnary encUnary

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
      (List.range 8).map (first (U z.1) z.2.1)) e' encLine := by
    exact listTabulate (const 8)
      (poly_first (u.comp (fst _ _)) (role.comp (fst _ _)) (snd _ _))
  exact (listAppend encPulse).comp (init.prod hp)

end Code

end DSA.Hardness.Wire
