/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimePhase

@[expose] public section

/-!
# Consecutive red and blue phases
-/

namespace DSA.Hardness.Arity
open Finset

variable {ι : Type} {H r a D : ℕ} {B : Grid.Band ι H} [Fintype ι]


set_option genSizeOf false in
structure Round (B : Grid.Band ι H) (r a D : ℕ) where
  red : Finset ℕ
  blue : Finset ℕ
  balance : blue.card + Fintype.card ι ≤ red.card
  disjoint : Disjoint red blue
  first : Phase B r a D (cells blue (21*(r*a))) red
  middle : Finset ℕ
  second : Phase B r a D middle blue
  middle_eq : middle = cells (first.output true ∪ first.output false) (21*a)

def Round.finals (u : Round B r a D) (c : Bool) := u.first.output c ∪ u.second.output (!c)

end DSA.Hardness.Arity
