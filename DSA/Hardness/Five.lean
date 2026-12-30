/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

@[expose] public section

/-! Local counts for the five-height construction. -/

namespace DSA.Hardness.Five

/-- A block has 44 positions outside its two walls. -/
theorem fillerCounts {a b : Nat} (h : 10*a + 12*b = 44) : a = 2 ∧ b = 2 := by
  omega

private theorem possibilities {G a b x y : Nat} (ha : a ≤ 2) (hb : b ≤ 2)
    (h : G = 10*a + 12*b) (k : G = 9*x + 13*y) :
    G = 0 ∨ G = 22 ∨ G = 44 := by
  have cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> omega

private theorem slotOne {a b c d : Nat} (h : 22 = 9*a + 10*b + 12*c + 13*d) :
    a = d := by
  by_cases hd : d = 0 <;> by_cases ha : a = 0 <;> omega

/-- At the first three full test slots the multiplicities of roles 1,4
persist from slot 1 to 2, and those of roles 3,4 from slot 2 to 3.
Only the capacities, the lifetimes and the subset of fillers matter. -/
theorem fullGap {G a b r₁ r₂ r₃ r₄ s₂ s₃ t₁ t₂ : Nat}
    (ha : a ≤ 2) (hb : b ≤ 2) (pieces : G = 10*a + 12*b)
    (first : G = 9*r₁ + 10*r₂ + 12*r₃ + 13*r₄)
    (second : G = 9*r₁ + 13*s₂ + 9*s₃ + 13*r₄)
    (third : G = 10*t₁ + 12*t₂ + 9*s₃ + 13*r₄) :
    G = 0 ∨ G = 44 := by
  have eq : G = 9*(r₁+s₃) + 13*(s₂+r₄) := by omega
  rcases possibilities ha hb pieces eq with h | h | h
  · exact Or.inl h
  · rw [h] at first second third eq
    have same := slotOne first
    have unique : r₁ + s₃ = 1 := by clear first third pieces; omega
    have left : s₃ + r₄ = 1 := by omega
    clear first second pieces eq
    by_cases h : s₃ = 0 <;> omega
  · exact Or.inr h

/-- The gap across a cut between consecutive blocks. When both pairs
of walls touch, the common offset of the final boundaries gives equal
left margins. In the other cases at least one margin vanishes. -/
theorem acrossCut {l₁ g₁ r₁ l₂ g₂ r₂ : Nat}
    (sum₁ : l₁ + g₁ + r₁ = 44) (sum₂ : l₂ + g₂ + r₂ = 44)
    (inside₁ : g₁ = 0 ∨ g₁ = 44) (inside₂ : g₂ = 0 ∨ g₂ = 44)
    (offset : g₁ = 0 → g₂ = 0 → l₁ = l₂)
    (left : l₂ = 0 → r₁ = 0 ∨ r₁ = 44)
    (right : r₁ = 0 → l₂ = 0 ∨ l₂ = 44) :
    r₁ + l₂ = 0 ∨ r₁ + l₂ = 44 := by
  omega

/-- Counting bound, with the geometric estimates and the four-role
test estimate as explicit premises. -/
theorem missingTriples {u D L F b runs R deficit : Nat}
    (hu : 1 ≤ u) (hL : L ≤ 2*u)
    (walls : F ≤ 4*u*D + 62)
    (blocks : b ≤ 6*F + 5*D + 62 + 4*u*D)
    (breaks : runs ≤ b + D + 1)
    (rooms : R ≤ b + 4*runs)
    (tests : deficit ≤ R + 36*L*D) :
    deficit ≤ 241*u*D + 2174 := by
  have du : D ≤ u*D := Nat.le_mul_of_pos_left D hu
  have ld := Nat.mul_le_mul_right D hL
  simp only [Nat.mul_assoc] at walls blocks tests ld ⊢
  omega

end DSA.Hardness.Five
