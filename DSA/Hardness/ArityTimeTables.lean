/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceTimeSource
public import DSA.Hardness.ReportTimeCycle
public import DSA.Hardness.ThreePaddingRepeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Printing disjoint copies of a bounded-occurrence formula

Concatenate the literal tables in copy order. The quotient of the
flat index by the original table length determines the offset added
to a variable name. This works even when a variable does not occur.
The empty table yields an empty table with no indices to read.
-/

namespace DSA.Hardness.Wire
open Triples Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

def repeatEntry (u : FormulaTable) (V k : ℕ) :=
  let v := u.getD (k % u.length) (0,false)
  (v.1 + V*(k / u.length),v.2)

def repeatTable (u : FormulaTable) (V n : ℕ) :=
  (List.range (n*u.length)).map (repeatEntry u V)

theorem Represents.repeatTable {u : FormulaTable} {M V : ℕ} {F : Formula M V}
    (h : Represents u F) (n : ℕ) :
    Represents (Wire.repeatTable u V n) (F.replicate n) := by
  have len : (Wire.repeatTable u V n).length = n*M*3 := by
    simp [Wire.repeatTable,h.length,Nat.mul_assoc]
  refine ⟨len,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨⟨k,c⟩,rfl⟩ := (@finProdFinEquiv n M).surjective i
  let v := finProdFinEquiv (c,j)
  let w := finProdFinEquiv (finProdFinEquiv (k,c),j)
  have ex : w.val < (Wire.repeatTable u V n).length := by rw [len]; exact w.isLt
  have idx : w.val = v.val + u.length*k.val := by
    rw [h.length]
    change j.val + 3*(c.val+M*k.val) = j.val + 3*c.val + M*3*k.val
    ring
  have low : v.val < u.length := by rw [h.length]; exact v.isLt
  have high : 0 < u.length := by omega
  have div : w.val / u.length = k.val := by
    rw [idx,Nat.add_mul_div_left _ _ high,Nat.div_eq_of_lt low,zero_add]
  have mod : w.val % u.length = v.val := by
    rw [idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ex,Option.getD_some,
    Formula.replicate_var,Formula.replicate_want]
  simp only [Wire.repeatTable,List.getElem_map,List.getElem_range]
  change repeatEntry u V w.val = _
  unfold repeatEntry
  rw [div,mod,show u.getD v.val (0,false) =
    ((F.var (c,j)).val,F.want (c,j)) from h.entry (c,j)]
  rfl

variable {α : Type} {e : α ↪ List Bool} {u : α → FormulaTable} {V k n : α → ℕ}

theorem poly_repeatEntry_of (hu : ComputableInPolyTime u e (encList ClauseInput.encAnswer))
    (hV : ComputableInPolyTime V e encUnary) (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => repeatEntry (u x) (V x) (k x)) e ClauseInput.encAnswer := by
  have pair := hk.prod hu.length_list'
  have v := listGetDWithInput hu (unary_mod.comp pair) (0,false)
  exact (unary_add' v.fst' (unary_mul' hV (unary_div.comp pair))).prod v.snd'

theorem poly_repeatTable_of (hu : ComputableInPolyTime u e (encList ClauseInput.encAnswer))
    (hV : ComputableInPolyTime V e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x => repeatTable (u x) (V x) (n x)) e
      (encList ClauseInput.encAnswer) := by
  have x := fst e encUnary
  exact listTabulate (unary_mul' hn hu.length_list')
    (poly_repeatEntry_of (hu.comp x) (hV.comp x) (snd e encUnary))

open ClauseInput in
def repeatedSource (n : ℕ) (φ : CNF ℕ) := repeatTable (sourceTable φ) (clauses φ * 3) n

theorem repeatedSource_represents (n : ℕ) (φ : CNF ℕ) :
    Represents (repeatedSource n φ) ((ClauseInput.source φ).replicate n) :=
  Represents.repeatTable (F := ClauseInput.source φ)
    ⟨ClauseInput.sourceTable_length φ,ClauseInput.sourceTable_eq φ⟩ n

@[fun_prop]
theorem poly_repeatedSource (n : ℕ) :
    ComputableInPolyTime (repeatedSource n) encCNF (encList ClauseInput.encAnswer) :=
  poly_repeatTable_of ClauseInput.poly_sourceTable
    (unary_mul' ClauseInput.poly_clauses (const 3)) (const n)

@[fun_prop]
theorem poly_repeatedCount (n : ℕ) :
    ComputableInPolyTime (fun φ => n * ClauseInput.count φ) encCNF encUnary :=
  unary_mul' (const n) ClauseInput.poly_count

end DSA.Hardness.Wire
