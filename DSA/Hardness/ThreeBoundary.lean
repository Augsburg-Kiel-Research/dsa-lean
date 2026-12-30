/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Spacing

@[expose] public section

/-!
# Final boundaries in good initial blocks

The first position above the final block containing the left wall is
covered. Its final block must contain the right wall. Across touching
initial blocks the final block containing the first right wall also
contains the next left wall.
-/

namespace DSA.Hardness.Three.Boundary
open Finset

variable {J : Type} (y : J → ℕ)
    (sep : ∀ i j, i ≠ j → Spacing.Separate (y i) 32 (y j) 32)
    {x l r x' l' r' : ℕ} {a b a' b' : J}

include sep in
theorem adjacent (hl : x ≤ l) (hmid : l+5 ≤ r) (hr : r+5 ≤ x+32)
    (ne : a ≠ b) (ha : y a ≤ l ∧ l+5 ≤ y a+32) (hb : y b ≤ r ∧ r+5 ≤ y b+32)
    (cover : ∀ p ∈ Ico x (x+32), ∃ k, p ∈ Ico (y k) (y k+32)) :
    y b = y a+32 := by
  have ab := sep a b ne
  unfold Spacing.Separate at ab
  obtain ⟨k,hk⟩ := cover (y a+32) (mem_Ico.mpr (by omega))
  have hk' := mem_Ico.mp hk
  have ak : a ≠ k := by
    intro e
    subst k
    omega
  have order := sep a k ak
  unfold Spacing.Separate at order
  by_cases eq : k = b
  · subst k
    omega
  rcases sep k b eq with h|h <;> omega

theorem cut (e : y b = y a+32) (hl : x ≤ l) (hr : r+5 ≤ x+32)
    (ha : y a ≤ l ∧ l+5 ≤ y a+32) (hb : y b ≤ r ∧ r+5 ≤ y b+32) :
    (l+5 ≤ x+(y b-x) ∧ x+(y b-x) ≤ r) ∧ (x+5 ≤ y b ∧ y b+5 ≤ x+32) := by
  omega

include sep

theorem same (e : y b = y a+32) (pos : x+5 ≤ y b ∧ y b+5 ≤ x+32)
    (e' : y b' = y a'+32) (pos' : x'+5 ≤ y b' ∧ y b'+5 ≤ x'+32)
    (touch : x+32 = x') : y b - x = y b' - x' := by
  have shared : b = a' := by
    by_contra ne
    rcases sep b a' ne with h|h <;> omega
  rw [← shared] at e'
  omega

theorem same_of_cover (hl : x ≤ l) (hmid : l+5 ≤ r) (hr : r+5 ≤ x+32)
    (ne : a ≠ b) (ha : y a ≤ l ∧ l+5 ≤ y a+32) (hb : y b ≤ r ∧ r+5 ≤ y b+32)
    (cover : ∀ p ∈ Ico x (x+32), ∃ k, p ∈ Ico (y k) (y k+32))
    (hl' : x' ≤ l') (hmid' : l'+5 ≤ r') (hr' : r'+5 ≤ x'+32)
    (ne' : a' ≠ b') (ha' : y a' ≤ l' ∧ l'+5 ≤ y a'+32)
    (hb' : y b' ≤ r' ∧ r'+5 ≤ y b'+32)
    (cover' : ∀ p ∈ Ico x' (x'+32), ∃ k, p ∈ Ico (y k) (y k+32))
    (touch : x+32 = x') : y b - x = y b' - x' := by
  have e := adjacent y sep hl hmid hr ne ha hb cover
  have e' := adjacent y sep hl' hmid' hr' ne' ha' hb' cover'
  exact same y sep e (cut y e hl hr ha hb).2 e' (cut y e' hl' hr' ha' hb').2 touch

end DSA.Hardness.Three.Boundary
