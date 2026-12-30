/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinRoutePlan
public import DSA.Hardness.WirePlanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Polynomial-time inverse routing for bisection

To recover a doubled room address, look up the coordinate label,
compute its occurrence rank and read the room with the same rank.
The formula and cover tables remain parameters of each scan.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace TwinRoute

abbrev encTag := encProd encUnary encBool

variable {α : Type} {e : α ↪ List Bool} {m q n x : α → ℕ} {a : α → Tag}
    {s t : α → ℕ → Tag}

theorem poly_group (hn : ComputableInPolyTime n e encUnary)
    (hs : ComputableInPolyTime (fun z : α × ℕ => s z.1 z.2) (encProd e encUnary) encTag)
    (ha : ComputableInPolyTime a e encTag) :
    ComputableInPolyTime (fun z => group (n z) (s z) (a z)) e (encList encUnary) :=
  filterWithInput (test := fun z i => decide (s z i = a z))
    (range.comp hn) (decide_eq' hs (ha.comp (fst e encUnary)))

theorem poly_back (hn : ComputableInPolyTime n e encUnary)
    (hs : ComputableInPolyTime (fun z : α × ℕ => s z.1 z.2) (encProd e encUnary) encTag)
    (ht : ComputableInPolyTime (fun z : α × ℕ => t z.1 z.2) (encProd e encUnary) encTag)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun z => back (n z) (s z) (t z) (x z)) e encUnary := by
  have lab : ComputableInPolyTime (fun z => t z (x z)) e encTag := ht.comp (id'.prod hx)
  exact listGetDWithInput (poly_group (s := s) hn hs lab)
    (idxOfWithInput (poly_group (s := t) hn ht lab) hx) 0

theorem poly_at {f : α → ℕ → ℕ × ℕ} {w : α → ℕ → ℕ}
    (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary)
    (hf : ComputableInPolyTime (fun z : α × ℕ => f z.1 z.2) (encProd e encUnary) Code.encPair)
    (hw : ComputableInPolyTime (fun z : α × ℕ => w z.1 z.2) (encProd e encUnary) encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime
      (fun z => back (m z * 2) (room (f z) (w z)) (coord (q z) (f z)) (x z)) e encUnary := by
  have p := fst e encUnary
  have i := (snd e encUnary).prod (const (encOut := encUnary) 2)
  have k := p.prod (unary_div.comp i)
  have lab := hf.comp k
  exact poly_back (s := fun z => room (f z) (w z)) (t := fun z => coord (q z) (f z))
    (unary_mul' hm (const 2))
    (lab.fst'.prod (unary_lt' (unary_mod.comp i) (hw.comp k)))
    (lab.snd'.prod (unary_lt' (unary_div.comp i) (hq.comp p))) hx

end TwinRoute

variable {α : Type} {e : α ↪ List Bool} {m q g x : α → ℕ}
    {f : α → ℕ → ℕ → ℕ × ℕ} {w : α → ℕ → ℕ}

theorem poly_routeBack (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary)
    (hf : ∀ g, ComputableInPolyTime (fun z : α × ℕ => f z.1 g z.2)
      (encProd e encUnary) Code.encPair)
    (hw : ComputableInPolyTime (fun z : α × ℕ => w z.1 z.2) (encProd e encUnary) encUnary)
    (g : ℕ) :
    ComputableInPolyTime (fun z : α × ℕ => routeBack (m z.1) (q z.1) (f z.1) (w z.1) g z.2)
      (encProd e encUnary) encUnary := by
  have p := fst e encUnary
  have k := (fst (encProd e encUnary) encUnary).fst'.prod (snd (encProd e encUnary) encUnary)
  exact TwinRoute.poly_at (f := fun z : α × ℕ => f z.1 g) (w := fun z => w z.1)
    (hm.comp p) (hq.comp p) ((hf g).comp k) (hw.comp k) (snd e encUnary)

theorem poly_routeBack_of (hm : ComputableInPolyTime m e encUnary)
    (hq : ComputableInPolyTime q e encUnary)
    (hf : ComputableInPolyTime (fun z : α × ℕ × ℕ => f z.1 z.2.1 z.2.2)
      (encProd e Code.encPair) Code.encPair)
    (hw : ComputableInPolyTime (fun z : α × ℕ => w z.1 z.2) (encProd e encUnary) encUnary)
    (hg : ComputableInPolyTime g e encUnary) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun z => routeBack (m z) (q z) (f z) (w z) (g z) (x z)) e encUnary := by
  have p := fst e encUnary
  exact TwinRoute.poly_at (f := fun z => f z (g z)) (w := w) hm hq
    (hf.comp (p.prod ((hg.comp p).prod (snd e encUnary)))) hw hx

end DSA.Hardness.Wire
