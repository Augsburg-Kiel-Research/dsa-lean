/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlacedFillSplit
public import DSA.Hardness.WireFillTime
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Computing unit filler addresses in polynomial time

All numbers used during the placement are unary. The address search
uses a bounded scan over the K possible cells in a slot.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {K N t : α → ℕ} {u : α → List (Job × ℕ)}

@[fun_prop]
theorem poly_available (hK : ComputableInPolyTime K e encUnary)
    (ht : ComputableInPolyTime t e encUnary)
    (hu : ComputableInPolyTime u e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => available (K x) (t x) (u x)) e (encList encUnary) := by
  polytime [available,occupiedAt]

@[fun_prop]
theorem poly_fillPlaced (hK : ComputableInPolyTime K e encUnary)
    (hN : ComputableInPolyTime N e encUnary)
    (hu : ComputableInPolyTime u e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => fillPlaced (K x) (N x) (u x)) e
      (encList (encProd encJob encUnary)) := by
  polytime [fillPlaced]

/-- The addresses alone, in the same order as the pieces of the filled input. -/
def filledBottoms (K N : ℕ) (u : List (Job × ℕ)) : List ℕ :=
  (fillPlaced K N u).map Prod.snd

@[fun_prop]
theorem poly_filledBottoms (hK : ComputableInPolyTime K e encUnary)
    (hN : ComputableInPolyTime N e encUnary)
    (hu : ComputableInPolyTime u e (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun x => filledBottoms (K x) (N x) (u x)) e (encList encUnary) :=
  mapWithInput (poly_fillPlaced hK hN hu) (snd e _).snd'

theorem filledBottoms_aligned (K N c : ℕ) {s : List Job} {u : List (Job × ℕ)}
    (h : u.map Prod.fst = pieces c s) :
    (filledBottoms K N u).length = (pieces c (fill K N s)).length ∧
    (pieces c (fill K N s)).zip (filledBottoms K N u) = fillPlaced K N u := by
  rw [← fillPlaced_split_fst K N c h,filledBottoms,List.length_map,List.length_map]
  refine ⟨rfl,?_⟩
  generalize fillPlaced K N u = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem filledBottoms_correct {J : Type} [Fintype J] {P : Prefix J} {K c : ℕ}
    {s : List Job} {u : List (Job × ℕ)} {y : P.Parts c → ℕ}
    (hu : u.map Prod.fst = pieces c s)
    (h : Prints (fun j => (job (P.splitAt c) j,y j)) u)
    (hp : (P.splitAt c).Packed y K) :
    let b := filledBottoms K (P.T+1) u
    let l := pieces c (fill K (P.T+1) s)
    b.length = l.length ∧ ∃ z, ((P.fill K).splitAt c).Packed z K ∧
      Prints (fun i => (job ((P.fill K).splitAt c) i,z i)) (l.zip b) := by
  have ab := filledBottoms_aligned K (P.T+1) c hu
  refine ⟨ab.1,?_⟩
  rw [ab.2]
  exact fillPlaced_split_correct h hp

end DSA.Hardness.Wire
