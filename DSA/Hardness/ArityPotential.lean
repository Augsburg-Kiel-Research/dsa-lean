/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityBand

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

variable {ι : Type} [Fintype ι] {H : ℕ}

/-- The initial chambers each start with one red parent. In later
rounds each missing red run can cost two singleton windows. -/
def loss (B : Grid.Band ι H) (R S : Finset ℕ) :=
  if S = ∅ then R.card - totalScore B R S else 2*(R.card-totalScore B R S)

end DSA.Hardness.Arity
