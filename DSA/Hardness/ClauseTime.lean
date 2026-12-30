/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Clause
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Reading the normalized formula on a multitape Turing machine

Input names are binary. Only their first occurrence indices are
converted to unary. Even a very large input name thus costs at most
the number of literal occurrences as an output index.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM

/-- Select one of the three positions, repeating the first literal
in a short clause. The empty-list defaults make lookup total. -/
def entry (φ : CNF ℕ) (i j : ℕ) : Literal ℕ :=
  let c := (normalize φ).getD i []
  c.getD j (c.headD (0,false))

/-- Read one zero-based clause and literal position. An invalid pair
gets the fixed default. For longer clauses this reads the same first
three positions as `formula`, independently of the width promise. -/
def query (φ : CNF ℕ) (i j : ℕ) : ℕ × Bool :=
  if i < clauses φ ∧ j < 3 then
    ((normalize φ).vars.idxOf (entry φ i j).1, (entry φ i j).2)
  else (0,false)

theorem query_default (φ : CNF ℕ) {i j : ℕ} (h : clauses φ ≤ i ∨ 3 ≤ j) :
    query φ i j = (0,false) := ite_eq_right (by omega)

theorem entry_eq (φ : CNF ℕ) (i : Occ (clauses φ)) :
    entry φ i.1.val i.2.val = literal φ i := by
  have hi : i.1.val < (normalize φ).length := i.1.isLt
  simp only [entry,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    Option.getD_some,literal,pick]
  rfl

theorem query_eq (φ : CNF ℕ) (i : Occ (clauses φ)) :
    query φ i.1.val i.2.val = (((formula φ).var i).val, (formula φ).want i) := by
  rw [query,ite_eq_left ⟨i.1.isLt,i.2.isLt⟩,entry_eq]
  rfl

@[fun_prop]
theorem poly_normalize :
    ComputableInPolyTime normalize encCNF encCNF := by
  unfold encCNF
  polytime [normalize]

@[fun_prop]
theorem poly_clauses :
    ComputableInPolyTime clauses encCNF encUnary :=
  CNF.computableInPolyTime_length (encV := encNat) poly_normalize

@[fun_prop]
theorem poly_nvars :
    ComputableInPolyTime nvars encCNF encUnary :=
  CNF.computableInPolyTime_vars_length (encV := encNat) poly_normalize

abbrev encQuery := encProd encCNF (encProd encUnary encUnary)
abbrev encAnswer := encProd encUnary encBool

theorem poly_entry :
    ComputableInPolyTime (fun x : CNF ℕ × ℕ × ℕ => entry x.1 x.2.1 x.2.2)
      encQuery (encProd encNat encBool) := by
  polytime [entry]

theorem poly_query :
    ComputableInPolyTime (fun x : CNF ℕ × ℕ × ℕ => query x.1 x.2.1 x.2.2)
      encQuery encAnswer := by
  have vars := ((CNF.computableInPolyTime_vars encNat).comp poly_normalize).comp
    (ComputableInPolyTime.fst encCNF (encProd encUnary encUnary))
  have indexed := ComputableInPolyTime.idxOfWithInput vars poly_entry.fst'
  have sign := poly_entry.snd'
  polytime [query]

@[fun_prop]
theorem poly_query_of {α : Type} {enc : α ↪ List Bool} {φ : α → CNF ℕ} {i j : α → ℕ}
    (hφ : ComputableInPolyTime φ enc encCNF)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => query (φ x) (i x) (j x)) enc encAnswer :=
  poly_query.comp (hφ.prod (hi.prod hj))

end DSA.Hardness.Triples.ClauseInput
