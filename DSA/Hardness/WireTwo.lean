/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwoTime
public import DSA.Hardness.ReportTime
public import DSA.Hardness.ThreeRead
public import DSA.Hardness.Six
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-!
# Printing the test calendars in the fixed-height arrays

The clause count, number of extra triples and number of bits are
independent unary inputs. Coordinates of test requests are computed
from the table of literals.
-/

namespace DSA.Hardness.Wire
open Triples Turing.MultiTapeTM ComputableInPolyTime

def threeTests (M p L : ℕ) (u : FormulaTable) : List Job :=
  make (84*L+21) (21*M+p) (TwoCode.plan L (21*M+p) (6*M+p) 5 (reports p u))

def sixTests (M p L : ℕ) (u : FormulaTable) : List Job :=
  make (56*L+12) (21*M+p) (Code.plan L (21*M+p) (6*M+p) 6 (reports p u))

theorem threeTests_correct {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (p L : ℕ) (hm : 0 < 21*M+p) :
    Prints (job (Three.tests (Triples.values p F) (witnesses p F) L hm).tape)
      (threeTests M p L u) :=
  TwoCode.emitted _ _ _ (h.reports_eq p) hm (by decide)

theorem sixTests_correct {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) (p L : ℕ) (hm : 0 < 21*M+p) :
    Prints (job (Grid.sixTests (Triples.values p F) (witnesses p F) L hm).tape)
      (sixTests M p L u) :=
  Code.emitted _ _ _ (h.reports_eq p) hm (by decide)

variable {α : Type} {e : α ↪ List Bool} {M p L : α → ℕ} {u : α → FormulaTable}

private theorem poly_reports_at (hp : ComputableInPolyTime p e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) (g : ℕ) :
    ComputableInPolyTime (fun z : α × ℕ => reports (p z.1) (u z.1) g z.2)
      (encProd e encUnary) Code.encPair :=
  poly_reports_of (hp.comp (fst e encUnary)) (hu.comp (fst e encUnary))
    (const g) (snd e encUnary)

@[fun_prop]
theorem poly_threeTests (hM : ComputableInPolyTime M e encUnary)
    (hp : ComputableInPolyTime p e encUnary) (hL : ComputableInPolyTime L e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => threeTests (M z) (p z) (L z) (u z)) e (encList encJob) := by
  have hm := unary_add' (unary_mul' (const 21) hM) hp
  have hq := unary_add' (unary_mul' (const 6) hM) hp
  have hc := TwoCode.poly_plan (f := fun z => reports (p z) (u z))
    hL hm hq (const 5) (poly_reports_at hp hu)
  exact poly_make (w := fun z => TwoCode.plan (L z) (21*M z+p z) (6*M z+p z) 5
    (reports (p z) (u z))) (unary_add' (unary_mul' (const 84) hL) (const 21)) hm hc

@[fun_prop]
theorem poly_sixTests (hM : ComputableInPolyTime M e encUnary)
    (hp : ComputableInPolyTime p e encUnary) (hL : ComputableInPolyTime L e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun z => sixTests (M z) (p z) (L z) (u z)) e (encList encJob) := by
  have hm := unary_add' (unary_mul' (const 21) hM) hp
  have hq := unary_add' (unary_mul' (const 6) hM) hp
  have hc := Code.poly_plan (f := fun z => reports (p z) (u z))
    hL hm hq (const 6) (poly_reports_at hp hu)
  exact poly_make (w := fun z => Code.plan (L z) (21*M z+p z) (6*M z+p z) 6
    (reports (p z) (u z))) (unary_add' (unary_mul' (const 56) hL) (const 12)) hm hc

end DSA.Hardness.Wire
