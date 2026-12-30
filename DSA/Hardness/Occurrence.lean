/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
## A bounded-occurrence formula by copying literal positions

Use one Boolean variable for each original literal position. Order
the original clauses first, then one implication for each dart
(point, label). Repeating the target literal writes each implication
with exactly three literal positions.
-/

namespace DSA.Hardness.Triples.Occurrence
open Finset
variable {M V D : ℕ}

abbrev Fiber (F : Formula M V) (x : Fin V) := {i : Occ M // F.var i = x}

/-- Each variable has a directed regular graph on its copies. The
rotation is a bijection of darts, so incoming and outgoing degrees
are equal even with parallel edges and loops. -/
structure Graph (F : Formula M V) (D : ℕ) where
  rot : ∀ x, Equiv.Perm (Fiber F x × Fin D)
  expansion : ∀ x, ∀ S : Finset (Fiber F x), 2*S.card ≤ Fintype.card (Fiber F x) →
    S.card ≤ (univ.filter (fun e : Fiber F x × Fin D => e.1 ∈ S ∧ (rot x e).1 ∉ S)).card

abbrev Dart (M D : ℕ) := Occ M × Fin D

/-- Order an occurrence by the clause and then the position within it. -/
def point : Occ M ≃ Fin (M*3) := finProdFinEquiv

/-- Clause order, with the original clauses first. -/
def index : Fin M ⊕ Dart M D ≃ Fin (M+M*3*D) :=
  ((Equiv.refl _).sumCongr ((point.prodCongr (Equiv.refl _)).trans
    finProdFinEquiv)).trans finSumFinEquiv

def flatten (F : Formula M V) (D : ℕ) : (Σ x, Fiber F x × Fin D) ≃ Dart M D where
  toFun e := (e.2.1.val,e.2.2)
  invFun e := ⟨F.var e.1,⟨e.1,rfl⟩,e.2⟩
  left_inv := by
    rintro ⟨x,⟨i,rfl⟩,j⟩
    rfl
  right_inv _ := rfl

namespace Graph
variable {F : Formula M V} (G : Graph F D)

def wire : Equiv.Perm (Dart M D) :=
  (flatten F D).symm.trans ((Equiv.sigmaCongrRight G.rot).trans (flatten F D))

theorem wire_apply (i : Occ M) (j : Fin D) :
    G.wire (i,j) =
      let e := G.rot (F.var i) (⟨i,rfl⟩,j)
      (e.1.val,e.2) := rfl

theorem wire_local (x : Fin V) (e : Fiber F x × Fin D) :
    G.wire (e.1.val,e.2) = ((G.rot x e).1.val,(G.rot x e).2) := by
  rcases e with ⟨⟨i,rfl⟩,j⟩
  rfl

theorem same (e : Dart M D) : F.var (G.wire e).1 = F.var e.1 :=
  (G.rot (F.var e.1) (⟨e.1,rfl⟩,e.2)).1.property

def copy : Formula (M+M*3*D) (M*3) where
  var i := match index.symm i.1 with
    | .inl c => point (c,i.2)
    | .inr e => if i.2 = 0 then point e.1 else point (G.wire e).1
  want i := match index.symm i.1 with
    | .inl c => F.want (c,i.2)
    | .inr _ => decide (i.2 ≠ 0)

@[simp] theorem copy_var_original (c : Fin M) (j : Fin 3) :
    G.copy.var (index (.inl c),j) = point (c,j) := by simp [copy]

@[simp] theorem copy_want_original (c : Fin M) (j : Fin 3) :
    G.copy.want (index (.inl c),j) = F.want (c,j) := by simp [copy]

@[simp] theorem copy_var_edge (e : Dart M D) (j : Fin 3) :
    G.copy.var (index (.inr e),j) =
      if j = 0 then point e.1 else point (G.wire e).1 := by simp [copy]

@[simp] theorem copy_want_edge (e : Dart M D) (j : Fin 3) :
    G.copy.want (index (.inr e),j) = decide (j ≠ 0) := by simp [copy]

end Graph
end DSA.Hardness.Triples.Occurrence
