/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ClauseTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Tabulating all literal occurrences

The flattened position of a literal is its clause index times three
plus its position in that clause. This is the order used in the
occurrence graph and the matching cycles.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

def flatQuery (φ : CNF ℕ) (k : ℕ) := query φ (k/3) (k%3)

theorem flatQuery_eq (φ : CNF ℕ) (k : Fin (clauses φ * 3)) :
    flatQuery φ k.val =
      (((formula φ).var (finProdFinEquiv.symm k)).val, (formula φ).want (finProdFinEquiv.symm k)) :=
  query_eq φ (finProdFinEquiv.symm k)

theorem flatQuery_default (φ : CNF ℕ) {k : ℕ} (h : clauses φ * 3 ≤ k) :
    flatQuery φ k = (0,false) := query_default φ (.inl (by omega))

theorem poly_flatQuery :
    ComputableInPolyTime (fun x : CNF ℕ × ℕ => flatQuery x.1 x.2)
      (encProd encCNF encUnary) encAnswer := by
  have x := snd encCNF encUnary
  have pair := x.prod (const (encOut := encUnary) 3)
  exact poly_query_of (fst _ _) (unary_div.comp pair) (unary_mod.comp pair)

def table (φ : CNF ℕ) := (List.range (clauses φ * 3)).map (flatQuery φ)

@[simp]
theorem table_length (φ : CNF ℕ) : (table φ).length = clauses φ * 3 := by
  simp [table]

theorem table_read (φ : CNF ℕ) (k : ℕ) :
    (table φ).getD k (0,false) = flatQuery φ k := by
  by_cases h : k < clauses φ * 3
  · have hk : k < (table φ).length := by simpa using h
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]
    simp [table]
  · have hk : (table φ).length ≤ k := by rw [table_length]; omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hk,Option.getD_none]
    exact (flatQuery_default φ (by omega)).symm

theorem table_eq (φ : CNF ℕ) (i : Occ (clauses φ)) :
    (table φ).getD (finProdFinEquiv i).val (0,false) =
      (((formula φ).var i).val,(formula φ).want i) := by
  rw [table_read,flatQuery_eq,Equiv.symm_apply_apply]

@[fun_prop]
theorem poly_table :
    ComputableInPolyTime table encCNF (encList encAnswer) :=
  listTabulate (unary_mul.comp (poly_clauses.prod (const 3))) poly_flatQuery

end DSA.Hardness.Triples.ClauseInput
