/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples
public import CslibFrontier.Logics.Propositional.CNF.Compact

@[expose] public section

/-!
## From variable-width CNF lists to three literal positions

A formula containing an empty clause is replaced by two opposing
unit clauses. The empty conjunction becomes one satisfiable unit.
In all other cases, repeat the first literal in any unfilled position.
Number variables by first occurrence, so large binary names do not
increase the index range.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL

def conflict : CNF ℕ := [[(0,true)],[(0,false)]]
def unit : CNF ℕ := [[(0,true)]]

def normalize (φ : CNF ℕ) : CNF ℕ :=
  if [] ∈ φ then conflict else if φ = [] then unit else φ

def clauses (φ : CNF ℕ) := (normalize φ).length
def nvars (φ : CNF ℕ) := (normalize φ).vars.length
def Width (φ : CNF ℕ) := ∀ c ∈ φ, c.length ≤ 3

variable {φ : CNF ℕ}

theorem nonempty (φ : CNF ℕ) : [] ∉ normalize φ := by
  unfold normalize
  split
  · simp [conflict]
  split
  · simp [unit]
  · assumption

theorem clause_bounds (φ : CNF ℕ) : 1 ≤ clauses φ ∧ clauses φ ≤ φ.length+1 := by
  unfold clauses normalize
  split
  · have : φ ≠ [] := by rintro rfl; contradiction
    have := List.length_pos_of_ne_nil this
    simp only [conflict,List.length_cons,List.length_nil]
    omega
  split
  · simp [unit]
  · exact ⟨List.length_pos_of_ne_nil (by assumption),Nat.le_succ _⟩

theorem width_normalize (hw : Width φ) : Width (normalize φ) := by
  unfold normalize
  split
  · simp [Width,conflict]
  split
  · simp [Width,unit]
  · exact hw

theorem variables_le (hw : Width φ) : nvars φ ≤ 3*clauses φ :=
  CNF.length_vars_le_mul_length (width_normalize hw)

/-- Get a literal or, past the end, repeat the first one. -/
def pick (c : Clause ℕ) (j : Fin 3) : Literal ℕ :=
  c[j.val]?.getD (c.headD (0,false))

theorem pick_mem {c : Clause ℕ} (h : c ≠ []) (j : Fin 3) : pick c j ∈ c := by
  unfold pick
  by_cases e : j.val < c.length
  · rw [List.getElem?_eq_getElem e]
    exact List.getElem_mem e
  · rw [List.getElem?_eq_none (le_of_not_gt e)]
    cases c with
    | nil => contradiction
    | cons l c => exact List.mem_cons_self

theorem pick_all {c : Clause ℕ} (hw : c.length ≤ 3) {l : Literal ℕ} (hl : l ∈ c) :
    ∃ j, pick c j = l := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hl
  refine ⟨⟨k,hk.trans_le hw⟩,?_⟩
  simp [pick,List.getElem?_eq_getElem hk]

def literal (φ : CNF ℕ) (i : Occ (clauses φ)) := pick ((normalize φ).get i.1) i.2

theorem literal_mem (φ : CNF ℕ) (i : Occ (clauses φ)) :
    literal φ i ∈ (normalize φ).get i.1 := by
  refine pick_mem (fun e => nonempty φ ?_) _
  rw [← e]
  exact List.get_mem _ _

theorem var_mem (φ : CNF ℕ) (i : Occ (clauses φ)) :
    (literal φ i).1 ∈ (normalize φ).vars :=
  CNF.mem_vars.mpr ⟨_,List.get_mem _ i.1,_,literal_mem φ i⟩

def formula (φ : CNF ℕ) : Formula (clauses φ) (nvars φ) where
  var i := ⟨(normalize φ).vars.idxOf (literal φ i).1,List.idxOf_lt_length_of_mem (var_mem φ i)⟩
  want i := (literal φ i).2

def compress (φ : CNF ℕ) (σ : ℕ → Bool) (x : Fin (nvars φ)) :=
  (normalize φ).vars[x.val]?.elim false σ

def restore (φ : CNF ℕ) (a : Fin (nvars φ) → Bool) (x : ℕ) :=
  if h : (normalize φ).vars.idxOf x < nvars φ then a ⟨_,h⟩ else false

theorem compress_var (σ : ℕ → Bool) (i : Occ (clauses φ)) :
    compress φ σ ((formula φ).var i) = σ (literal φ i).1 := by
  simp [compress,formula,List.getElem?_idxOf (var_mem φ i)]

theorem restore_var (a : Fin (nvars φ) → Bool) (i : Occ (clauses φ)) :
    restore φ a (literal φ i).1 = a ((formula φ).var i) := by
  have h : (normalize φ).vars.idxOf (literal φ i).1 < nvars φ :=
    List.idxOf_lt_length_of_mem (var_mem φ i)
  rw [restore,dite_eq_left h]
  rfl

theorem sat_normalize : (normalize φ).Satisfiable ↔ φ.Satisfiable := by
  unfold normalize
  split
  · rename_i h
    constructor
    · rintro ⟨σ,hσ⟩
      cases e : σ 0 <;> simp [conflict,e] at hσ
    · rintro ⟨σ,hσ⟩
      have := (CNF.eval_eq_true_iff _ _).mp hσ _ h
      contradiction
  split
  · subst φ
    exact iff_of_true ⟨fun _ => true,rfl⟩ ⟨fun _ => true,rfl⟩
  · exact Iff.rfl

theorem yes (hw : Width φ) (hs : φ.Satisfiable) : ∃ a, (formula φ).Satisfies a := by
  obtain ⟨σ,hσ⟩ := sat_normalize.mpr hs
  refine ⟨compress φ σ,fun c => ?_⟩
  have hc := List.get_mem (normalize φ) c
  obtain ⟨l,hl,e⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp hσ _ hc)
  obtain ⟨j,hj⟩ := pick_all (width_normalize hw _ hc) hl
  have eq : literal φ (c,j) = l := hj
  exact ⟨j,by rw [compress_var]; change _ = (literal φ (c,j)).2; rw [eq]; exact e⟩

theorem holds (a : Fin (nvars φ) → Bool) (c : Fin (clauses φ)) (hw : Width φ) :
    ((normalize φ).get c).eval (restore φ a) = true ↔
      ∃ j, a ((formula φ).var (c,j)) = (formula φ).want (c,j) := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,e⟩
    obtain ⟨j,hj⟩ := pick_all (width_normalize hw _ (List.get_mem _ c)) hl
    have eq : literal φ (c,j) = l := hj
    exact ⟨j,by rw [← restore_var a (c,j)]; change _ = (literal φ (c,j)).2; rw [eq]; exact e⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,literal_mem φ (c,j),by rw [restore_var]; exact hj⟩

theorem sat_iff (hw : Width φ) : (∃ a, (formula φ).Satisfies a) ↔ φ.Satisfiable := by
  refine ⟨?_,yes hw⟩
  rintro ⟨a,ha⟩
  refine sat_normalize.mp ⟨restore φ a,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  exact (holds _ i hw).mpr (ha i)

end DSA.Hardness.Triples.ClauseInput
