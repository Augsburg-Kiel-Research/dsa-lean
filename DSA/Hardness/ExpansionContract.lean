/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Occurrence
public import DSA.Hardness.Cycles

@[expose] public section

/-!
## Contracting an expander to any smaller vertex count

Fit m vertices in b rows of n slots, filling whole rows first. Each
column becomes one vertex and the row number becomes part of the dart
label. Slots beyond m are completed by loops. The first row ensures
that every vertex has a representative. Consequently both sides of
a pulled-back cut have at least the size of the original minority.
-/

namespace DSA.Hardness.Expansion
open Finset

section Cuts
variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]
  (p : Equiv.Perm (V × D))

def crossing (S : Finset V) :=
  univ.filter (fun x : V × D => x.1 ∈ S ∧ (p x).1 ∉ S)

def Expands : Prop :=
  ∀ S : Finset V, 2*S.card ≤ Fintype.card V → S.card ≤ (crossing p S).card

theorem crossing_reverse (sym : Function.Involutive p) (S : Finset V) :
    (crossing p Sᶜ).card ≤ (crossing p S).card := by
  apply card_le_card_of_injOn p _ p.injective.injOn
  intro x hx
  simpa only [mem_coe, crossing, mem_filter, mem_univ, true_and, mem_compl, not_not,
    sym x, and_comm] using hx

theorem both_sides (sym : Function.Involutive p) (exp : Expands p)
    (S : Finset V) (k : ℕ) (left : k ≤ S.card) (right : k ≤ Sᶜ.card) :
    k ≤ (crossing p S).card := by
  by_cases h : 2*S.card ≤ Fintype.card V
  · exact left.trans (exp S h)
  · have := card_add_card_compl S
    exact (right.trans (exp Sᶜ (by omega))).trans (crossing_reverse p sym S)

end Cuts

section Padding
variable {m t d : ℕ} (h : m ≤ t) (p : Equiv.Perm (Fin m × Fin d))

def addSlot (x : Fin m × Fin d) : Fin t × Fin d := (Fin.castLE h x.1,x.2)

theorem addSlot_injective : Function.Injective (addSlot (d:=d) h) := by
  intro x y he
  exact Prod.ext (Fin.ext (congrArg (fun z => z.1.val) he)) (congrArg (fun z : Fin t × Fin d => z.2) he)

def padded (x : Fin t × Fin d) :=
  if e : x.1.val < m then addSlot h (p (⟨x.1.val,e⟩,x.2)) else x

theorem padded_slot (x : Fin m × Fin d) : padded h p (addSlot h x) = addSlot h (p x) := by
  simp [padded,addSlot]

theorem padded_sym (sym : Function.Involutive p) : Function.Involutive (padded h p) := by
  intro x
  by_cases e : x.1.val < m
  · let z : Fin m × Fin d := (⟨x.1.val,e⟩,x.2)
    have he : x = addSlot h z := rfl
    rw [he,padded_slot,padded_slot,sym z]
  · simp [padded,e]

end Padding

section Contraction
variable {V : Type} {m n b d : ℕ} (e : Fin n ≃ V) (h : m ≤ b*n)
  (p : Equiv.Perm (Fin m × Fin d)) (sym : Function.Involutive p)

/-- The label consists of the row and the original port number. -/
def slots (b d : ℕ) : V × Fin (b*d) ≃ Fin (b*n) × Fin d :=
  (e.symm.prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((Equiv.prodComm _ _).trans finProdFinEquiv).prodCongr (Equiv.refl _)))

def contract : Equiv.Perm (V × Fin (b*d)) :=
  (slots e b d).trans ((padded_sym h p sym).toPerm.trans (slots e b d).symm)

def column (x : Fin m) : V := e (finProdFinEquiv.symm (Fin.castLE h x)).2

theorem column_surjective (hm : n ≤ m) : Function.Surjective (column e h) := by
  intro v
  let i := e.symm v
  have hn := i.isLt
  have hb : 0 < b := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.zero_mul] at h
    omega
  let z : Fin b := ⟨0,hb⟩
  have he : Fin.castLE h (Fin.castLE hm i) = finProdFinEquiv (z,i) := by
    apply Fin.ext
    change i.val = i.val + n*0
    simp
  refine ⟨Fin.castLE hm i,?_⟩
  rw [column,he,Equiv.symm_apply_apply]
  exact e.apply_symm_apply v

def dart (x : Fin m × Fin d) : V × Fin (b*d) := (slots e b d).symm (addSlot h x)

theorem dart_column (x : Fin m × Fin d) : (dart e h x).1 = column e h x.1 := rfl

theorem dart_rotate (x : Fin m × Fin d) :
    contract e h p sym (dart e h x) = dart e h (p x) := by
  change (slots e b d).symm (padded h p ((slots e b d) ((slots e b d).symm (addSlot h x)))) = _
  rw [Equiv.apply_symm_apply,padded_slot]
  rfl

theorem contract_expands [Fintype V] [DecidableEq V] (hm : n ≤ m) (exp : Expands p) :
    Expands (contract e h p sym) := by
  intro S hs
  let lift (U : Finset V) := univ.filter (fun x => column e h x ∈ U)
  have size (U : Finset V) : U.card ≤ (lift U).card := by
    apply card_le_card_of_surjOn (column e h)
    intro v hv
    obtain ⟨x,hx⟩ := column_surjective e h hm v
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hv⟩,hx⟩
  have other : S.card ≤ (lift S)ᶜ.card := by
    rw [show (lift S)ᶜ = lift Sᶜ by ext; simp [lift]]
    have := card_add_card_compl S
    exact le_trans (by omega : S.card ≤ Sᶜ.card) (size _)
  refine (both_sides p sym exp _ _ (size S) other).trans ?_
  apply card_le_card_of_injOn (dart e h)
  · intro x hx
    simpa only [mem_coe, crossing, lift, mem_filter, mem_univ, true_and, dart_rotate,
      dart_column] using hx
  · exact ((slots e b d).symm.injective.comp (addSlot_injective h)).injOn

end Contraction

end DSA.Hardness.Expansion
