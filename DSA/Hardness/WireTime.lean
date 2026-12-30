/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireClock
public import DSA.Hardness.WireEmit
public import DSA.Hardness.WireSplice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {N m : α → ℕ} {w : α → ℕ → ℕ → List Pulse}

@[fun_prop]
theorem poly_product {A B : Type} {a : A ↪ List Bool} {b : B ↪ List Bool}
    {s : α → List A} {t : α → List B} (hs : ComputableInPolyTime s e (encList a))
    (ht : ComputableInPolyTime t e (encList b)) :
    ComputableInPolyTime (fun x => (s x).product (t x)) e (encList (encProd a b)) := by
  have h : ComputableInPolyTime (fun x : α × A => (t x.1).map (Prod.mk x.2))
      (encProd e a) (encList (encProd a b)) :=
    mapWith (show ComputableInPolyTime id (encProd a b) (encProd a b) from id') (snd e a) (ht.comp (fst e a))
  exact flatMapWith h id' hs

@[fun_prop]
theorem poly_keys (hN : ComputableInPolyTime N e encUnary)
    (hm : ComputableInPolyTime m e encUnary) :
    ComputableInPolyTime (fun x => allKeys (N x) (m x)) e (encList encJob) := by
  polytime [allKeys]

@[fun_prop]
theorem poly_make (hN : ComputableInPolyTime N e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (hw : ComputableInPolyTime (fun z : α × ℕ × ℕ => w z.1 z.2.1 z.2.2)
      (encProd e (encProd encUnary encUnary)) encLine) :
    ComputableInPolyTime (fun x => make (N x) (m x) (w x)) e (encList encJob) := by
  have wk : ComputableInPolyTime (fun z : α × Key => w z.1 z.2.2.1 z.2.2.2)
      (encProd e encJob) encLine :=
    hw.comp ((fst e encJob).prod (snd e encJob).snd')
  have hk := (snd e encJob).fst'
  exact mapWith (Pulse.poly_emit wk hk) id'
    (filterWithInput (poly_keys hN hm) (Pulse.poly_fires wk hk))

theorem poly_duration (hN : ComputableInPolyTime N e encUnary)
    (hw : ComputableInPolyTime (fun z : α × ℕ × ℕ => w z.1 z.2.1 z.2.2)
      (encProd e (encProd encUnary encUnary)) encLine) :
    ComputableInPolyTime (fun x => duration (N x) (w x)) e encUnary := by
  have wk : ComputableInPolyTime (fun x => w x 0 0) e encLine :=
    hw.comp (id'.prod (const (0,0)))
  exact unary_sub' (Pulse.poly_time wk hN) (const 1)

@[fun_prop]
theorem poly_join {s : α → List Item} {t : α → List Job}
    (hN : ComputableInPolyTime N e encUnary)
    (hm : ComputableInPolyTime m e encUnary)
    (hs : ComputableInPolyTime s e (encList encItem))
    (ht : ComputableInPolyTime t e (encList encJob)) :
    ComputableInPolyTime (fun x => join (N x) (m x) (s x) (t x)) e (encList encJob) := by
  polytime [join,extendBlue,shift]

end DSA.Hardness.Wire
