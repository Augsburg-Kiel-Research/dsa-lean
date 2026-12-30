/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinReserve

@[expose] public section

/-!
# Real rank of the lifetime vectors

Use the factorization definition of rank. It is the least m for
which all occupancy vectors are real linear combinations of m
vectors of length n. One vector for every distinct lifetime suffices.
-/

namespace DSA.Join.Rows
open Finset Tucker
open scoped Classical

variable {π Γ : Type} [Fintype π]

noncomputable def groups (g : π → Γ) := univ.image g

theorem generated_groups (n : ℕ) (g : π → Γ) (z : Units π → ℕ) :
    Generated n g z (groups g).card := by
  let e := Fintype.equivFinOfCardEq (α := ↥(groups g)) (Fintype.card_coe (groups g))
  refine ⟨fun i => occupancy g z (e.symm i).val,fun t => ?_⟩
  by_cases ht : t ∈ groups g
  · let i := e ⟨t,ht⟩
    refine ⟨fun k => if i = k then 1 else 0,fun j _ => ?_⟩
    simp [value,i]
  · have he : units g t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact ht (mem_image.mpr ⟨i.1,mem_univ _,mem_units.mp hi⟩)
    exact ⟨0,fun j _ => by simp [value,occupancy,he]⟩

noncomputable def rank (n : ℕ) (g : π → Γ) (z : Units π → ℕ) : ℕ :=
  Nat.find (show ∃ m, Generated n g z m from ⟨_,generated_groups n g z⟩)

theorem generated_rank (n : ℕ) (g : π → Γ) (z : Units π → ℕ) :
    Generated n g z (rank n g z) :=
  Nat.find_spec (show ∃ m, Generated n g z m from ⟨_,generated_groups n g z⟩)

theorem rank_le {n m : ℕ} {g : π → Γ} {z : Units π → ℕ} (h : Generated n g z m) :
    rank n g z ≤ m :=
  Nat.find_min' (show ∃ m, Generated n g z m from ⟨_,generated_groups n g z⟩) h

theorem rank_groups (n : ℕ) (g : π → Γ) (z : Units π → ℕ) :
    rank n g z ≤ (groups g).card := rank_le (generated_groups n g z)

end DSA.Join.Rows
