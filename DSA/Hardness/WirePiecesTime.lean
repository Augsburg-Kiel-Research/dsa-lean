/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePiecesJoin
public import DSA.Hardness.WireClock
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial-time splitting of unary job lists

The input supplies both the cutoff and the list. Each new job can
be generated from its old job, its part index and the cutoff.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {c : α → ℕ} {s : α → List Job}
    {u : α → List (Job × ℕ)}

@[fun_prop]
theorem poly_pieces (hc : ComputableInPolyTime c e encUnary)
    (hs : ComputableInPolyTime s e (encList encJob)) :
    ComputableInPolyTime (fun x => pieces (c x) (s x)) e (encList encJob) := by
  polytime [pieces,multiplicity,part]

@[fun_prop]
theorem poly_piecesAt (hc : ComputableInPolyTime c e encUnary)
    (hu : ComputableInPolyTime u e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => piecesAt (c x) (u x)) e
      (encList (encProd encJob encUnary)) := by
  polytime [piecesAt,multiplicity,part]

@[fun_prop]
theorem poly_halves (hc : ComputableInPolyTime c e encUnary)
    (hs : ComputableInPolyTime s e (encList encJob)) :
    ComputableInPolyTime (fun x => halves (c x) (s x)) e (encList encJob) := by
  polytime [halves]

@[fun_prop]
theorem poly_joinPlaced {h w : α → ℕ} {a : α → List (Item × ℕ)} {v : α → List (Job × ℕ)}
    (hh : ComputableInPolyTime h e encUnary)
    (hw : ComputableInPolyTime w e encUnary)
    (hc : ComputableInPolyTime c e encUnary)
    (hu : ComputableInPolyTime a e (encList (encProd encItem encUnary)))
    (hv : ComputableInPolyTime v e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => joinPlaced (h x) (w x) (c x) (a x) (v x)) e
      (encList (encProd encJob encUnary)) := by
  polytime [joinPlaced,extendBlue,shift]

end DSA.Hardness.Wire
