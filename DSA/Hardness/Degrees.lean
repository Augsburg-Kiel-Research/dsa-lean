/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples

@[expose] public section

/-!
# Degree bounds before padding

For each coordinate a short label distinguishes all rows in a fiber.
The argument treats the three literal positions separately, including
when a variable appears more than once in a clause.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V : ℕ}

private theorem degree_bound {α β : Type} [DecidableEq α] [Fintype β]
    (f : Row M → α) (label : Row M → β)
    (h : ∀ i j, f i = f j → label i = label j → i = j) (x : α) :
    (univ.filter (fun i => f i = x)).card ≤ Fintype.card β := by
  rw [← card_univ]
  refine card_le_card_of_injOn label (fun i _ => mem_univ _) ?_
  intro i hi j hj e
  exact h i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e

/-- A given token has one cycle row, at most one first completion,
and one free completion for each of the two remaining pairs. -/
private def tokenLabel : Row M → Bool × Bool
  | .inl _ => (false,false)
  | .inr (.inl _) => (false,true)
  | .inr (.inr (_,k,_)) => (true,k)

theorem degree_X (F : Formula M V) (x : Token M) :
    (univ.filter (fun i => X F i = x)).card ≤ 4 := by
  refine (degree_bound (X F) tokenLabel ?_ x).trans (by simp)
  rintro (⟨i,b⟩ | i | ⟨i,k,b⟩) (⟨j,d⟩ | j | ⟨j,l,d⟩) h e <;>
    simp [X, tokenLabel] at h e ⊢
  · exact h
  · exact h.1
  · exact ⟨h.1,e,h.2⟩

/-- A clause slot needs only its literal position and token bit.
For cycle slots the bit determines which occurrence to recover. -/
private def slotLabel : Row M → Fin 3 × Bool
  | .inl (_,b) => (0,b)
  | .inr (.inl i) => (i.2,false)
  | .inr (.inr (i,_,b)) => (i.2,b)

theorem degree_Y (s : Slot M) :
    (univ.filter (fun i => Y i = s)).card ≤ 6 := by
  refine (degree_bound (Y (M := M)) slotLabel ?_ s).trans (by simp)
  rintro (⟨i,b⟩ | i | ⟨i,k,b⟩) (⟨j,d⟩ | j | ⟨j,l,d⟩) h e <;>
    simp [Y, slotLabel] at h e ⊢
  · exact ⟨h,e⟩
  · exact Prod.ext h e
  · exact ⟨Prod.ext h.1 e.1,h.2,e.2⟩

theorem degree_Z (F : Formula M V) (C : Cycle F) (s : Slot M) :
    (univ.filter (fun i => Z F C i = s)).card ≤ 6 := by
  refine (degree_bound (Z F C) slotLabel ?_ s).trans (by simp)
  rintro (⟨i,b⟩ | i | ⟨i,k,b⟩) (⟨j,d⟩ | j | ⟨j,l,d⟩) h e <;>
    simp [Z, slotLabel] at h e ⊢
  · subst d
    refine ⟨?_,rfl⟩
    split at h
    · exact C.next.injective h
    · exact h
  · exact Prod.ext h e
  · exact ⟨Prod.ext h.1 e.1,h.2,e.2⟩

end DSA.Hardness.Triples
