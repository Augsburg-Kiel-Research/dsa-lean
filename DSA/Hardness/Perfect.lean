/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples
import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# A perfect matching from a satisfying assignment

Index the selected rows by their second coordinate. In each clause,
swap a satisfied occurrence with position zero. The first pair takes
the freed token at that occurrence, and the two free pairs take the
other two freed tokens.
-/

namespace DSA.Hardness.Triples

open Finset

variable {M V : ℕ} (F : Formula M V) (C : Cycle F) (a : Fin V → Bool)

private abbrev ClauseSlot (M : ℕ) := Fin M ⊕ (Fin M × Bool)

private def position : ClauseSlot M → Occ M
  | .inl c => (c, 0)
  | .inr (c,k) => (c, if k then 2 else 1)

private theorem position_inj : Function.Injective (position (M := M)) := by
  rintro (c | ⟨c, k⟩) (d | ⟨d, l⟩) h
  · simpa [position] using h
  · cases l <;> simp [position] at h
  · cases k <;> simp [position] at h
  · cases k <;> cases l <;> simp [position] at h ⊢ <;> exact h

variable (win : Fin M → Fin 3)

private def permute (i : Occ M) : Occ M :=
  (i.1, Equiv.swap 0 (win i.1) i.2)

private theorem permute_inj : Function.Injective (permute win) := by
  rintro ⟨c,j⟩ ⟨d,k⟩ h
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  exact Prod.ext rfl ((Equiv.swap 0 (win c)).injective e)

private def pick : Slot M → Row M
  | .inl i => cyc i (a (F.var i))
  | .inr (.inl c) => first (c,win c)
  | .inr (.inr (c,k)) =>
    let i := permute win (position (.inr (c,k)))
    free i k (!a (F.var i))

private theorem pick_y (s : Slot M) : Y (pick F a win s) = s := by
  rcases s with i | c | ⟨c,k⟩ <;> rfl

private theorem pick_clause (hw : ∀ c, a (F.var (c,win c)) = F.want (c,win c))
    (p : ClauseSlot M) :
    X F (pick F a win (.inr p)) =
      (permute win (position p), !a (F.var (permute win (position p)))) := by
  rcases p with c | ⟨c,k⟩
  · simp [X, pick, first, position, permute, hw]
  · rfl

private theorem pick_x_inj (hw : ∀ c, a (F.var (c,win c)) = F.want (c,win c)) :
    Function.Injective (X F ∘ pick F a win) := by
  have disjoint (i : Occ M) (p : ClauseSlot M) :
      X F (pick F a win (.inl i)) ≠ X F (pick F a win (.inr p)) := by
    rw [pick_clause F a win hw]
    intro h
    obtain ⟨e, he⟩ := Prod.mk.inj h
    change a (F.var i) = !a (F.var (permute win (position p))) at he
    rw [e] at he
    cases hval : a (F.var (permute win (position p))) <;> simp [hval] at he
  rintro (i | p) (j | q) h
  · exact congrArg Sum.inl (Prod.mk.inj h).1
  · exact (disjoint i q h).elim
  · exact (disjoint j p h.symm).elim
  · simp only [Function.comp_apply, pick_clause F a win hw] at h
    exact congrArg Sum.inr (position_inj (permute_inj win (Prod.mk.inj h).1))

private theorem shift_inj :
    Function.Injective (fun i => if a (F.var i) then C.next i else i) := by
  let f := fun i => if a (F.var i) then C.next i else i
  have stable (i) : F.var (f i) = F.var i := by
    unfold f
    split
    · exact C.same i
    · rfl
  intro i j h
  have e : F.var i = F.var j := (stable i).symm.trans ((congrArg F.var h).trans (stable j))
  dsimp only at h
  rw [e] at h
  split at h
  · exact C.next.injective h
  · exact h

private theorem pick_z_inj : Function.Injective (Z F C ∘ pick F a win) := by
  have eq (p : ClauseSlot M) : Z F C (pick F a win (.inr p)) = .inr p := by
    rcases p with c | ⟨c,k⟩ <;> rfl
  rintro (i | p) (j | q) h
  · exact congrArg Sum.inl (shift_inj F C a (Sum.inl.inj h))
  · simp only [Function.comp_apply, eq] at h
    simp [pick, cyc, Z] at h
  · simp only [Function.comp_apply, eq] at h
    simp [pick, cyc, Z] at h
  · simpa only [Function.comp_apply, eq] using h

/-- A satisfying assignment yields a matching of all six tokens per clause. -/
theorem perfect (ha : F.Satisfies a) :
    ∃ A : Finset (Row M), Matching F C A ∧ A.card = 6*M := by
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice ha
  have hy : Function.LeftInverse Y (pick F a w) := pick_y F a w
  have inj {β : Type} (f : Row M → β) (hf : Function.Injective (f ∘ pick F a w)) :
      Set.InjOn f ↑(univ.image (pick F a w)) := by
    intro x hx y hy' e
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy'
    exact congrArg (pick F a w) (hf e)
  refine ⟨univ.image (pick F a w),
    ⟨inj (X F) (pick_x_inj F a w hw), inj Y ?_, inj (Z F C) (pick_z_inj F C a w)⟩, ?_⟩
  · intro i j e
    simpa only [Function.comp_apply, pick_y] using e
  · rw [card_image_of_injective _ hy.injective, card_univ, slot_card]

end DSA.Hardness.Triples
