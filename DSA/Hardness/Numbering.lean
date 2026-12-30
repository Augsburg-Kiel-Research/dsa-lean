/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Cycles
public import DSA.Hardness.Extend

@[expose] public section

/-!
# Numbering the triple list and adding isolated triples

The indexing uses explicit sum and product bijections. Restricting any
matching to the original rows never increases its deficit.
-/

namespace DSA.Hardness.Triples
open Finset

section
variable {R T : Type} {m q p : ℕ}
    (e : Fin m ≃ R ⊕ Fin p) (f : T ⊕ Fin p ≃ Fin q) (g : R → T)

private theorem add_dummies {A : Finset R} (h : Set.InjOn g ↑A) :
    Set.InjOn (extend e f g) ↑((A.disjSum univ).image e.symm) := by
  intro i hi j hj he
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
  simp only [extend, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq] at he
  apply congrArg e.symm
  rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, id_eq, reduceCtorEq] at he ⊢
  · exact h (inl_mem_disjSum.mp hi') (inl_mem_disjSum.mp hj') he
  · exact he

private theorem drop_dummies [DecidableEq R] {A : Finset (Fin m)}
    (h : Set.InjOn (extend e f g) ↑A) : Set.InjOn g ↑(A.image e).toLeft := by
  intro i hi j hj he
  obtain ⟨r, hr, hir⟩ := mem_image.mp (mem_toLeft.mp hi)
  obtain ⟨s, hs, hjs⟩ := mem_image.mp (mem_toLeft.mp hj)
  have heq := h hr hs (by simp only [extend, hir, hjs, Sum.map_inl, he])
  exact Sum.inl.inj (hir.symm.trans ((congrArg e heq).trans hjs))

def numberSum {r t : ℕ} (a : R ≃ Fin r) (b : T ≃ Fin t) :
    R ⊕ T ≃ Fin (r+t) := (a.sumCongr b).trans finSumFinEquiv

def numberProd {r t : ℕ} (a : R ≃ Fin r) (b : T ≃ Fin t) :
    R × T ≃ Fin (r*t) := (a.prodCongr b).trans finProdFinEquiv

end

variable {M V : ℕ}

def numberRows : Row M ≃ Fin (21*M) :=
  (numberSum (numberProd finProdFinEquiv finTwoEquiv.symm)
    (numberSum finProdFinEquiv
      (numberProd finProdFinEquiv (numberProd finTwoEquiv.symm finTwoEquiv.symm)))).trans
        (finCongr (by omega))

def numberTokens : Token M ≃ Fin (6*M) :=
  (numberProd finProdFinEquiv finTwoEquiv.symm).trans (finCongr (by omega))

def numberSlots : Slot M ≃ Fin (6*M) :=
  (numberSum finProdFinEquiv
    (numberSum (Equiv.refl _) (numberProd (Equiv.refl _) finTwoEquiv.symm))).trans
      (finCongr (by omega))

variable (p : ℕ)

def index : Fin (21*M+p) ≃ Row M ⊕ Fin p :=
  (numberSum numberRows (Equiv.refl _)).symm

def token : Token M ⊕ Fin p ≃ Fin (6*M+p) :=
  numberSum numberTokens (Equiv.refl _)

def slot : Slot M ⊕ Fin p ≃ Fin (6*M+p) :=
  numberSum numberSlots (Equiv.refl _)

variable (F : Formula M V)

/-- The three coordinates in the fully numbered instance. -/
def values (g : Fin 3) : Fin (21*M+p) → Fin (6*M+p) :=
  if g = 0 then extend (index p) (token p) (X F)
  else if g = 1 then extend (index p) (slot p) Y
  else extend (index p) (slot p) (Z F (cycle F))

theorem pad {A : Finset (Row M)} (h : Matching F (cycle F) A) :
    ∃ B : Finset (Fin (21*M+p)), (∀ g, Set.InjOn (values p F g) ↑B) ∧ B.card = A.card + p := by
  let e := index (M := M) p
  refine ⟨(A.disjSum univ).image e.symm, ?_, ?_⟩
  · intro g
    unfold values
    split
    · exact add_dummies e _ _ h.x
    split
    · exact add_dummies e _ _ h.y
    · exact add_dummies e _ _ h.z
  · rw [card_image_of_injective _ e.symm.injective, card_disjSum, card_univ, Fintype.card_fin]

theorem unpad {B : Finset (Fin (21*M+p))} (h : ∀ g, Set.InjOn (values p F g) ↑B) :
    ∃ A : Finset (Row M), Matching F (cycle F) A ∧ (6*M - A.card) ≤ 6*M+p - B.card := by
  let : DecidableEq (Row M) := inferInstance
  let e := index (M := M) p
  refine ⟨(B.image e).toLeft, ⟨?_,?_,?_⟩, ?_⟩
  · exact drop_dummies e (token p) _ (h 0)
  · exact drop_dummies e (slot p) _ (h 1)
  · exact drop_dummies e (slot p) _ (h 2)
  · have bound := card_le_univ (B.image e).toRight
    rw [Fintype.card_fin] at bound
    have eq := card_toLeft_add_card_toRight (u := B.image e)
    rw [card_image_of_injective _ e.injective] at eq
    omega

end DSA.Hardness.Triples
