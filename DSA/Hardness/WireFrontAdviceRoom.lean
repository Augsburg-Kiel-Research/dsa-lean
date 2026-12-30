/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SplitTest
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-!
# Translating suffix colors into physical addresses

The quotient selects a free room and the remainder is the cell offset
inside it. Multiplying the room index by two skips the blue blocks.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

def roomAddress (w i : ℕ) := 2*(i/w)*w+i%w

@[fun_prop]
theorem poly_roomAddress {α : Type} {e : α ↪ List Bool} {w i : α → ℕ}
    (hw : ComputableInPolyTime w e encUnary) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => roomAddress (w x) (i x)) e encUnary :=
  unary_add' (unary_mul' (unary_mul' (const 2) (unary_div' hi hw)) hw) (unary_mod' hi hw)

theorem roomAddress_eq {I : Type} [Fintype I] [DecidableEq I] {m w : ℕ}
    (S : Prefix I) (xs : List I) (all : ∀ i, i ∈ xs)
    (hw : 0 < w) (unit : ∀ i, S.height i = 1)
    (peak : S.input.peak ≤ ((m*w : ℕ) : ℚ)) (i : I) :
    roomAddress w (Box.Algorithm.color S.input ∅ xs i) =
      (S.unitLayout xs all hw unit peak).bottom i := rfl

theorem roomAddress_splitLayout {I : Type} [Fintype I] [DecidableEq I] {m w c : ℕ}
    (S : Prefix I) (xs : List (S.Parts c)) (all : ∀ i, i ∈ xs)
    (hw : 0 < w) (short : ∀ i, S.height i ≤ c)
    (peak : S.input.peak ≤ ((m*w : ℕ) : ℚ)) (i : S.Parts c) :
    roomAddress w (Box.Algorithm.color (S.splitAt c).input ∅ xs i) =
      (S.splitLayout xs all hw short peak).bottom i := rfl

open Tests

theorem roomAddress_splitRooms {m q ℓ L z K c : ℕ} (p : Prefix.Scale m ℓ L z K)
    {v W : Fin 3 → Fin m → Fin q} (hw : Lists v W) (hc : 210*L+1 ≤ c)
    (xs : List ((p.tests v W).tape.Parts c)) (all : ∀ i, i ∈ xs)
    (i : (p.tests v W).tape.Parts c) :
    roomAddress (4*(210*L))
      (Box.Algorithm.color ((p.tests v W).tape.splitAt c).input ∅ xs i) =
      (p.splitRooms hw hc xs all).bottom i := rfl

theorem roomAddress_840 {m q ℓ L z K c : ℕ} (p : Prefix.Scale m ℓ L z K)
    {v W : Fin 3 → Fin m → Fin q} (hw : Lists v W) (hc : 210*L+1 ≤ c)
    (xs : List ((p.tests v W).tape.Parts c)) (all : ∀ i, i ∈ xs)
    (i : (p.tests v W).tape.Parts c) :
    roomAddress (840*L)
      (Box.Algorithm.color ((p.tests v W).tape.splitAt c).input ∅ xs i) =
      (p.splitRooms hw hc xs all).bottom i := by
  rw [show 840*L = 4*(210*L) by omega]
  exact roomAddress_splitRooms p hw hc xs all i

end DSA.Hardness.Wire
