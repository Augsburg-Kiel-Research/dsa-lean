/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinWeightData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {p i : α → ℕ} {u : α → FormulaTable}

private theorem poly_freeWeight (hu : ComputableInPolyTime u e encFormulaTable)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => freeWeight (u z) (i z)) e encUnary := by
  have two := unary_div' hi (const 2)
  have four := unary_div' hi (const 4)
  have third := (unary_mod' four (const 3)).decide_eq' (const 2)
  have b := (of_finite (encIn := encBool) (encOut := encUnary) bit).comp
    (listGetDWithInput hu four (0,false)).snd'
  have matchBit := (unary_mod' hi (const 2)).decide_eq' b
  exact ((unary_mod' two (const 2)).decide_eq' (const 1)).ite_decide
    (third.ite_decide (const 1) (const 0))
    (third.ite_decide (const 0) (matchBit.ite_decide (const 1) (const 0)))

@[fun_prop]
theorem poly_weights_of (hp : ComputableInPolyTime p e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun z => weights (p z) (u z) (i z)) e encUnary := by
  have hn := (length_list (encProd encUnary encBool)).comp hu
  have n2 := unary_mul' (const 2) hn
  have n3 := unary_mul' (const 3) hn
  have n7 := unary_mul' (const 7) hn
  have third := (unary_mod' (unary_sub' hi n2) (const 3)).decide_eq' (const 2)
  exact (unary_lt' hi n2).ite_decide (const 1)
    ((unary_lt' hi n3).ite_decide (third.ite_decide (const 0) (const 1))
      ((unary_lt' hi n7).ite_decide (poly_freeWeight hu (unary_sub' hi n3))
        ((unary_lt' hi (unary_add' n7 hp)).ite_decide (const 2) (const 0))))

end DSA.Hardness.Wire
