/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceTimeWire
public import DSA.Hardness.ClauseOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

/-!
# Polynomial-time compilation of the bounded-occurrence source

The original clauses keep their order and use a fresh variable at
each literal. Each following clause is indexed by a dart and checks
one implication between two copies of the original variable. The
rotation query computes the positive endpoint of that implication.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Occurrence Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

def copyQuery (φ : CNF ℕ) (i j : ℕ) : ℕ × Bool :=
  if i < clauses φ then
    let k := j + 3*i
    (k,((table φ).getD k (0,false)).2)
  else
    let k := (i - clauses φ) / Expansion.degree
    let p := (i - clauses φ) % Expansion.degree
    if j = 0 then (k,false) else ((Expansion.wire (table φ) k p).1,true)

private theorem read_copy {M V d : ℕ} (F : Formula M V) (G : Graph F d) (hd : 0 < d)
    (u : List (ℕ × Bool)) (read : ∀ i : Occ M, u.getD (point i).val (0,false) =
      ((F.var i).val,F.want i))
    (move : ℕ → ℕ → ℕ × ℕ)
    (edge : ∀ (k : Occ M) (p : Fin d), move (point k).val p.val = ((point (G.wire (k,p)).1).val,(G.wire (k,p)).2.val))
    (i : Occ (M + M*3*d)) :
    (if i.1.val < M then
        let k := i.2.val + 3*i.1.val
        (k,(u.getD k (0,false)).2)
      else
        let k := (i.1.val - M) / d
        let p := (i.1.val - M) % d
        if i.2.val = 0 then (k,false) else ((move k p).1,true)) =
        ((G.copy.var i).val,G.copy.want i) := by
  rcases i with ⟨i,j⟩
  obtain ⟨c|⟨k,p⟩,rfl⟩ := (@Occurrence.index M d).surjective i
  · have e : (Occurrence.index (D := d) (.inl c)).val = c.val := rfl
    simp only [e,c.isLt,ite_true,Graph.copy_var_original,Graph.copy_want_original]
    have h : u.getD (j.val+3*c.val) (0,false) =
        ((F.var (c,j)).val,F.want (c,j)) := read (c,j)
    rw [h]
    rfl
  · have e : (Occurrence.index (.inr (k,p))).val = M + (p.val + d*(point k).val) := rfl
    have mod : (p.val + d*(point k).val) % d = p.val := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.isLt]
    have div : (p.val + d*(point k).val) / d = (point k).val := by
      rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt p.isLt,zero_add]
    simp only [e,Nat.not_lt_of_ge (Nat.le_add_right _ _),ite_false,
      Graph.copy_var_edge,Graph.copy_want_edge,Nat.add_sub_cancel_left,div,mod]
    by_cases hj : j = 0
    · simp [hj]
    · have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [hj,h,edge]

theorem copyQuery_eq (φ : CNF ℕ) (i : Occ (count φ)) :
    copyQuery φ i.1.val i.2.val = (((source φ).var i).val,(source φ).want i) :=
  read_copy (formula φ) (Expansion.graph (formula φ)) Expansion.degree_pos
    (table φ) (table_eq φ) (Expansion.wire (table φ)) (Expansion.wire_eq φ) i

private theorem poly_count_aux (d : ℕ) :
    ComputableInPolyTime (fun φ => clauses φ + clauses φ * 3 * d) encCNF encUnary :=
  unary_add.comp (poly_clauses.prod
    (unary_mul.comp ((unary_mul.comp (poly_clauses.prod (const 3))).prod
      (const d))))

@[fun_prop]
theorem poly_count : ComputableInPolyTime count encCNF encUnary :=
  poly_count_aux Expansion.degree

theorem poly_copyQuery :
    ComputableInPolyTime (fun x : CNF ℕ × ℕ × ℕ => copyQuery x.1 x.2.1 x.2.2)
      (encProd encCNF (encProd encUnary encUnary)) encAnswer := by
  have φ := fst encCNF (encProd encUnary encUnary)
  have ij := snd encCNF (encProd encUnary encUnary)
  have u := poly_table.comp φ
  have m := poly_clauses.comp φ
  have k := unary_add.comp (ij.snd'.prod (unary_mul.comp ((const 3).prod ij.fst')))
  have pair := (unary_sub.comp (ij.fst'.prod m)).prod (const (encOut := encUnary) Expansion.degree)
  have x := unary_div.comp pair
  have y := Expansion.wire_time_of u x (unary_mod.comp pair)
  exact (unary_lt.comp (ij.fst'.prod m)).ite_decide
    (k.prod (listGetDWithInput u k (0,false)).snd')
    ((ij.snd'.decide_eq' (const 0)).ite_decide
      (x.prod (const false)) (y.fst'.prod (const true)))

def sourceTable (φ : CNF ℕ) :=
  (List.range (count φ*3)).map (fun k => copyQuery φ (k/3) (k%3))

@[simp]
theorem sourceTable_length (φ : CNF ℕ) : (sourceTable φ).length = count φ*3 := by
  simp [sourceTable]

theorem sourceTable_eq (φ : CNF ℕ) (i : Occ (count φ)) :
    (sourceTable φ).getD (finProdFinEquiv i).val (0,false) =
      (((source φ).var i).val,(source φ).want i) := by
  have e : (finProdFinEquiv i).val < (sourceTable φ).length := by
    rw [sourceTable_length]
    exact (finProdFinEquiv i).isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e,Option.getD_some]
  simp only [sourceTable,List.getElem_map,List.getElem_range]
  have h := copyQuery_eq φ (finProdFinEquiv.symm (finProdFinEquiv i))
  exact h.trans (by rw [Equiv.symm_apply_apply])

@[fun_prop]
theorem poly_sourceTable :
    ComputableInPolyTime sourceTable encCNF (encList encAnswer) := by
  have pair := (snd encCNF encUnary).prod (const (encOut := encUnary) 3)
  exact listTabulate (unary_mul.comp (poly_count.prod (const 3)))
    (poly_copyQuery.comp ((fst encCNF encUnary).prod
      ((unary_div.comp pair).prod (unary_mod.comp pair))))

end DSA.Hardness.Triples.ClauseInput
