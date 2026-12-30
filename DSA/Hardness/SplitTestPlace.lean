/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SplitTestParts

@[expose] public section

/-!
## Moving splitting past concatenation and filling

Only the suffix needs a new placement. Existing prefix intervals can be
subdivided in place, even for blue requests that persist throughout the
suffix. Extra unit requests are carried across the split unchanged.
-/

namespace DSA.Hardness.Prefix

variable {J I : Type} (P : Prefix J) (S : Prefix I) (c : ℕ)

/-- Associate the expanded labels to jobs of the partially split instance. -/
def spliceOwner : (P.splice S).Parts c → J ⊕ S.Parts c
  | ⟨.inl j,_⟩ => .inl j
  | ⟨.inr i,k⟩ => .inr ⟨i,k⟩

def spliceOffset : (P.splice S).Parts c → ℕ
  | ⟨.inl _,k⟩ => k.val
  | ⟨.inr _,_⟩ => 0

def spliceCells (y : J ⊕ S.Parts c → ℕ) (i : (P.splice S).Parts c) :=
  y (P.spliceOwner S c i) + P.spliceOffset S c i

theorem split_splice {y : J ⊕ S.Parts c → ℕ} {H : ℕ}
    (hp : (P.splice (S.splitAt c)).Packed y H) :
    ((P.splice S).splitAt c).Packed (P.spliceCells S c y) H := by
  refine hp.refine_cells _ (P.spliceOwner S c) (P.spliceOffset S c) ?_ ?_ ?_ ?_
  · rintro ⟨(j | i), k⟩ <;> rfl
  · rintro ⟨(j | i), k⟩ <;> rfl
  · rintro ⟨(j | i), k⟩
    · exact P.part_inside c j k
    · exact (Nat.zero_add _).le
  · rintro ⟨(i | i), k⟩ ⟨(j | j), l⟩ ne he
    · have eq : i = j := Sum.inl.inj he
      subst j
      exact P.part_apart c i k l (fun e => ne (by rw [e]))
    · cases he
    · cases he
    · have eq : (⟨i,k⟩ : S.Parts c) = ⟨j,l⟩ := Sum.inr.inj he
      cases eq
      exact (ne rfl).elim

variable [Fintype J] (K : ℕ)

/-- The number of fillers in each slot is unchanged by splitting. -/
def carryExtra (e : P.Extra K) : (P.splitAt c).Extra K :=
  ⟨e.1, ⟨e.2.val, by rw [P.split_extra]; exact e.2.isLt⟩⟩

theorem carryExtra_injective : Function.Injective (P.carryExtra c K) := by
  rintro ⟨t,i⟩ ⟨u,j⟩ he
  have eq : t = u := congrArg Sigma.fst he
  subst u
  have eq' : i = j := Fin.ext (congrArg (fun e => e.2.val) he)
  rw [eq']

def fillOwner : (P.fill K).Parts c → P.Parts c ⊕ (P.splitAt c).Extra K
  | ⟨.inl j,k⟩ => .inl ⟨j,k⟩
  | ⟨.inr e,_⟩ => .inr (P.carryExtra c K e)

theorem fillOwner_injective : Function.Injective (P.fillOwner c K) := by
  rintro ⟨(i | i), k⟩ ⟨(j | j), l⟩ he
  · have eq : (⟨i,k⟩ : P.Parts c) = ⟨j,l⟩ := Sum.inl.inj he
    cases eq
    rfl
  · cases he
  · cases he
  · have eq := P.carryExtra_injective c K (Sum.inr.inj he)
    subst j
    have one : (P.fill K).copies c (.inr i) = 1 := by
      unfold copies
      split <;> rfl
    have hk := k.isLt
    have hl := l.isLt
    have e : k = l := Fin.ext (by omega)
    rw [e]

def fillCells {y : P.Parts c → ℕ} {H : ℕ} (hk : K ≤ H)
    (hp : (P.splitAt c).Packed y H) (i : (P.fill K).Parts c) :=
  Sum.elim y ((P.splitAt c).fillerCell K hk hp) (P.fillOwner c K i)

/-- Every filler receives an unused cell of the appropriate slot in
the split instance, even though its label came from filling first. -/
theorem fillCells_packed {y : P.Parts c → ℕ} {H : ℕ} (hk : K ≤ H)
    (hp : (P.splitAt c).Packed y H) :
    ((P.fill K).splitAt c).Packed (P.fillCells c K hk hp) H := by
  have h := (P.splitAt c).fill_place K hk hp
  refine h.refine_cells _ (P.fillOwner c K) (fun _ => 0) ?_ ?_ ?_ ?_
  · rintro ⟨(j | e), k⟩ <;> rfl
  · rintro ⟨(j | e), k⟩ <;> rfl
  · rintro ⟨(j | e), k⟩
    · exact (Nat.zero_add _).le
    · change 0 + (P.fill K).partHeight c (.inr e) ≤ 1
      unfold partHeight
      split <;> exact le_rfl
  · exact fun _ _ ne eq => (ne (P.fillOwner_injective c K eq)).elim

theorem split_fill {y : P.Parts c → ℕ} {H : ℕ} (hk : K ≤ H)
    (hp : (P.splitAt c).Packed y H) :
    ∃ z, ((P.fill K).splitAt c).Packed z H :=
  ⟨_, P.fillCells_packed c K hk hp⟩

end DSA.Hardness.Prefix
