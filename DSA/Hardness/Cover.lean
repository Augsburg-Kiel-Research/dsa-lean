/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples

@[expose] public section

/-!
# A double cover independent of satisfiability

Use both cycle rows at every occurrence. The first pair takes the allowed
tokens at positions 0 and 1. The two free pairs take the remaining tokens
of these positions and both tokens at position 2, respectively.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V : ℕ} (F : Formula M V)

def coverWeight : Row M → ℕ
  | .inl _ => 1
  | .inr (.inl i) => if i.2 = 2 then 0 else 1
  | .inr (.inr (i,true,_)) => if i.2 = 2 then 1 else 0
  | .inr (.inr (i,false,b)) => if i.2 = 2 then 0 else if b = F.want i then 1 else 0

private theorem sum_rows (f : Row M → ℕ) :
    (∑ j, f j) = ∑ i : Occ M, (f (cyc i true) + f (cyc i false) +
      (f (first i) + (f (free i true true) + f (free i false true) +
        (f (free i true false) + f (free i false false))))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    cyc, first, free, sum_add_distrib]

private theorem cover_x (i : Occ M) (b : Bool) :
    (∑ j, if X F j = (i,b) then coverWeight F j else 0) = 2 := by
  rw [sum_rows, Fintype.sum_eq_single i]
  · cases b <;> by_cases h : i.2 = 2 <;> cases hw : F.want i <;>
      simp [cyc, first, free, X, coverWeight, h, hw]
  · intro j hj
    simp [cyc, first, free, X, hj]

private theorem cover_y (x : Slot M) :
    (∑ j, if Y j = x then coverWeight F j else 0) = 2 := by
  rw [sum_rows]
  rcases x with i | c | ⟨c,k⟩
  · simp [cyc, first, free, Y, coverWeight, sum_add_distrib]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single c]
    · have h3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      simp [h3, cyc, first, free, Y, coverWeight]
    · intro d hd
      simp [cyc, first, free, Y, hd]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single c]
    · have h3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      cases k <;> simp [h3, cyc, first, free, Y, coverWeight]
      cases h₀ : F.want (c, 0) <;> cases h₁ : F.want (c, 1) <;> rfl
    · intro d hd
      simp [cyc, first, free, Y, hd]

private theorem cover_z (C : Cycle F) (x : Slot M) :
    (∑ j, if Z F C j = x then coverWeight F j else 0) = 2 := by
  rcases x with i | p
  · rw [sum_rows]
    simp [cyc, first, free, Z, coverWeight, sum_add_distrib, ← Equiv.eq_symm_apply]
  · refine Eq.trans ?_ (cover_y F (.inr p))
    apply Fintype.sum_congr
    rintro (⟨i,b⟩ | i | ⟨i,k,b⟩) <;> simp [Y, Z]

theorem coverWeight_spec (C : Cycle F) :
    (∀ i, coverWeight F i ≤ 1) ∧
    (∀ x, (∑ i, if X F i = x then coverWeight F i else 0) = 2) ∧
    (∀ x, (∑ i, if Y i = x then coverWeight F i else 0) = 2) ∧
    (∀ x, (∑ i, if Z F C i = x then coverWeight F i else 0) = 2) := by
  refine ⟨?_, ?_, cover_y F, cover_z F C⟩
  · rintro (⟨i,b⟩ | i | ⟨i,k,b⟩)
    · exact le_rfl
    · simp only [coverWeight]
      split <;> decide
    · cases k <;> simp only [coverWeight] <;> split <;> first | decide | split <;> decide
  · rintro ⟨i,b⟩
    exact cover_x F i b

/-- Every formula admits a double cover using distinct rows, even when it
has no satisfying assignment. -/
theorem double_cover (C : Cycle F) :
    ∃ w : Row M → ℕ, (∀ i, w i ≤ 1) ∧
      (∀ x, (∑ i, if X F i = x then w i else 0) = 2) ∧
      (∀ x, (∑ i, if Y i = x then w i else 0) = 2) ∧
      (∀ x, (∑ i, if Z F C i = x then w i else 0) = 2) :=
  ⟨coverWeight F,coverWeight_spec F C⟩

end DSA.Hardness.Triples
