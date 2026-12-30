/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ReportTimeValues
public import DSA.Hardness.ReportTimeWitness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Polynomial-time reports for the two lists of the calendar

An input consists of a padding count, the formula table, a coordinate
number, and a rank. The answer gives the coordinate at that rank in the
triple list and in the distinguished list. No matching is needed.
-/

namespace DSA.Hardness.Wire
open Triples Turing.MultiTapeTM ComputableInPolyTime

def reports (p : ℕ) (t : FormulaTable) (g x : ℕ) : ℕ × ℕ :=
  (coordinate t g x, marker (7*t.length+p) (2*t.length+p) (coordinate t g) x)

theorem Represents.reports_eq {M V : ℕ} {F : Formula M V} {t : FormulaTable}
    (h : Represents t F) (p : ℕ) (g : Fin 3) (x : Fin (21*M+p)) :
    reports p t g.val x.val = ((values p F g x).val,(witnesses p F g x).val) := by
  refine Prod.ext (h.coordinate_eq p g x) ?_
  simp only [reports,h.length,show 7*(M*3) = 21*M by omega,show 2*(M*3) = 6*M by omega]
  exact marker_eq (values p F g) (onto p F g) _ (h.coordinate_eq p g) x

theorem reports_eq {M V : ℕ} {F : Formula M V} {t : FormulaTable}
    (hl : t.length = M*3)
    (he : ∀ i : Occ M, t.getD (finProdFinEquiv i).val (0,false) =
      ((F.var i).val,F.want i)) (p : ℕ) (g : Fin 3) (x : Fin (21*M+p)) :
    reports p t g.val x.val = ((values p F g x).val,(witnesses p F g x).val) :=
  Represents.reports_eq ⟨hl,he⟩ p g x

abbrev encFormulaTable := encList (encProd encUnary encBool)
abbrev encReport := encProd encUnary (encProd encFormulaTable (encProd encUnary encUnary))

section
variable {α : Type} {e : α ↪ List Bool} {t : α → FormulaTable} {p g x n : α → ℕ}
    (hp : ComputableInPolyTime p e encUnary)
    (ht : ComputableInPolyTime t e encFormulaTable)
    (hg : ComputableInPolyTime g e encUnary)
    (hx : ComputableInPolyTime x e encUnary)

include ht hx in
theorem poly_nextPosition :
    ComputableInPolyTime (fun z => nextPosition (t z) (x z)) e encUnary := by
  have v := ClauseInput.poly_ranks.comp (ht.prod (listGetDWithInput ht hx (0,false)).fst')
  have j := unary_add' (idxOfWithInput v hx) (const 1)
  exact listGetDWithInput v
    ((unary_lt' j ((length_list encUnary).comp v)).ite_decide j (const 0)) 0

include ht hg hx in
private theorem poly_cycleEntry :
    ComputableInPolyTime (fun z => cycleEntry (t z) (g z) (x z)) e encUnary := by
  have k := unary_div' hx (const 2)
  exact (hg.decide_eq' (const 0)).ite_decide hx
    ((hg.decide_eq' (const 1)).ite_decide k
      (((unary_mod' hx (const 2)).decide_eq' (const 1)).ite_decide (poly_nextPosition ht k) k))

include ht hg hx in
private theorem poly_firstEntry :
    ComputableInPolyTime (fun z => firstEntry (t z) (g z) (x z)) e encUnary := by
  have b := (of_finite (encIn := encBool) (encOut := encUnary) (fun u => bit (!u))).comp
    (listGetDWithInput ht hx (0,false)).snd'
  exact (hg.decide_eq' (const 0)).ite_decide (unary_add' (unary_mul' (const 2) hx) b)
    (unary_add' ((length_list (encProd encUnary encBool)).comp ht) (unary_div' hx (const 3)))

include hg hx in
private theorem poly_freeEntry (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun z => freeEntry (n z) (g z) (x z)) e encUnary :=
  (hg.decide_eq' (const 0)).ite_decide
    (unary_add' (unary_mul' (const 2) (unary_div' hx (const 4))) (unary_mod' hx (const 2)))
    (unary_add' (unary_add' (unary_add' hn (unary_div' hn (const 3)))
      (unary_mul' (const 2) (unary_div' hx (const 12))))
      (unary_mod' (unary_div' hx (const 2)) (const 2)))

include ht hg hx in
@[fun_prop]
theorem poly_coordinate :
    ComputableInPolyTime (fun z => coordinate (t z) (g z) (x z)) e encUnary := by
  have hn := (length_list (encProd encUnary encBool)).comp ht
  have n2 := unary_mul' (const 2) hn
  have n3 := unary_mul' (const 3) hn
  have n7 := unary_mul' (const 7) hn
  exact (unary_lt' hx n2).ite_decide (poly_cycleEntry ht hg hx)
    ((unary_lt' hx n3).ite_decide (poly_firstEntry ht hg (unary_sub' hx n2))
      ((unary_lt' hx n7).ite_decide (poly_freeEntry hg (unary_sub' hx n3) hn)
        (unary_add' n2 (unary_sub' hx n7))))

include ht hg hx in
private theorem poly_tally (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun z => tally (n z) (coordinate (t z) (g z)) (x z)) e encUnary := by
  have f := fst e encUnary
  have read := poly_coordinate (ht.comp f) (hg.comp f) (snd e encUnary)
  exact (length_list encUnary).comp (filterWithInput (range.comp hn) (unary_le' read (hx.comp f)))

include hp ht hg hx in
@[fun_prop]
theorem poly_reports_of :
    ComputableInPolyTime (fun z => reports (p z) (t z) (g z) (x z)) e
      (encProd encUnary encUnary) := by
  have hn := (length_list (encProd encUnary encBool)).comp ht
  have m := unary_add' (unary_mul' (const 7) hn) hp
  have q := unary_add' (unary_mul' (const 2) hn) hp
  have f := fst e encUnary
  have y := snd e encUnary
  have count := poly_tally (ht.comp f) (hg.comp f) y (m.comp f)
  have cond := unary_le' (unary_add' count (q.comp f))
    (unary_add' (hx.comp f) (unary_add' y (const 1)))
  exact (poly_coordinate ht hg hx).prod ((unary_lt' hx q).ite_decide hx
    ((length_list encUnary).comp (filterWithInput (range.comp q) cond)))

end

theorem poly_reports :
    ComputableInPolyTime (fun z : ℕ × FormulaTable × ℕ × ℕ => reports z.1 z.2.1 z.2.2.1 z.2.2.2)
      encReport (encProd encUnary encUnary) := by
  have r := snd encUnary (encProd encFormulaTable (encProd encUnary encUnary))
  exact poly_reports_of (fst _ _) r.fst' r.snd'.fst' r.snd'.snd'

end DSA.Hardness.Wire
