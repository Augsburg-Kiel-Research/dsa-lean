/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinMakeList
public import DSA.Hardness.WireTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encTwinKey := encProd encUnary encJob

theorem poly_makeTwins {α : Type} {e : α ↪ List Bool} {N m : α → ℕ}
    {t : α → ℕ → ℕ → List Pulse} {b : α → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hN : ComputableInPolyTime N e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (ht : ComputableInPolyTime (fun z : α × ℕ × ℕ => t z.1 z.2.1 z.2.2)
      (encProd e (encProd encUnary encUnary)) encLine)
    (hb : ComputableInPolyTime
      (fun z : α × ℕ × ℕ × ℕ × ℕ => b z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (encProd e encTwinKey) encUnary) :
    ComputableInPolyTime (fun x => makeTwins (N x) (m x) (t x) (b x))
      e (encList (encProd encJob encUnary)) := by
  have wk : ComputableInPolyTime (fun z : α × Key => t z.1 z.2.2.1 z.2.2.2)
      (encProd e encJob) encLine :=
    ht.comp ((fst e encJob).prod (snd e encJob).snd')
  have hk := (snd e encJob).fst'
  have keys := filterWithInput (test := fun x z => Pulse.fires (t x z.2.1 z.2.2) z.1)
    (poly_keys hN hm) (Pulse.poly_fires wk hk)
  have both := poly_product keys (range.comp (const 2))
  let pair := encProd encJob encUnary
  have p := fst e pair
  have k := (snd e pair).fst'
  have j := (snd e pair).snd'
  have a := (Pulse.poly_emit wk hk).comp (p.prod k)
  have args := k.fst'.prod (k.snd'.fst'.prod (k.snd'.snd'.prod j))
  exact mapWithInput both (a.prod (hb.comp (p.prod args)))

end DSA.Hardness.Wire
