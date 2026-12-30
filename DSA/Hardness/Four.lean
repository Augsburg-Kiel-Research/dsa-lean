/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

@[expose] public section

/-!
## Four fixed heights

The test requests have heights U−1, U and U+1. A full checkpoint with
n requests, p tall and q short, satisfies nU+p = 4U+q. Two unchanged
roles in a comparison use 2U between them, leaving capacity 2U for the
two changing roles. The fixed-height array takes U = 6.
-/

namespace DSA.Hardness.Four

variable {U n p q : Nat}

/-- The minimum request height rules out a fifth request. -/
theorem capacity (hU : 6 ≤ U) (space : n * (U-1) ≤ 4*U) : n ≤ 4 := by
  apply Classical.byContradiction
  intro h
  have := Nat.mul_le_mul_right (U-1) (show 5 ≤ n by omega)
  omega

/-- At a full checkpoint, n is the total, p and q count adjustments
of +1 and −1. The conclusion also applies when two roles are fixed. -/
theorem fullRoom (hU : 6 ≤ U) (hp : p ≤ n) (hq : q ≤ n)
    (load : n*U + p = 4*U + q) : n = 4 ∧ p = q := by
  have hu : n ≤ 4 := capacity hU (by rw [Nat.mul_sub, Nat.mul_one]; omega)
  have hl : 4 ≤ n := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_right U (show n ≤ 3 by omega)
    omega
  have he : n = 4 := by omega
  rw [he] at load
  exact ⟨he, by omega⟩

/-- The four initial checkpoints. Roles 1 and 2 persist through the
first pair, then roles 1 and 4 persist through the last three. The two
middle roles are replaced as a pair at both of the last transitions. -/
theorem initialization {a b c d e f g h i j : Nat} (hU : 6 ≤ U)
    (one : (a+b+c+d)*U + a = 4*U + b)
    (two : (a+b+e+f)*U + (a+e) = 4*U + (b+f))
    (three : (a+g+h+f)*U + a = 4*U + f)
    (four : (a+i+j+f)*U + (a+j) = 4*U + (i+f)) :
    a = 1 ∧ b = 1 ∧ e = 1 ∧ f = 1 ∧ i = 1 ∧ j = 1 := by
  have := fullRoom hU (by omega) (by omega) one
  have := fullRoom hU (by omega) (by omega) two
  have := fullRoom hU (by omega) (by omega) three
  have := fullRoom hU (by omega) (by omega) four
  omega

/-- At the end of a class change there are three continuing requests. -/
theorem class_change (hU : 6 ≤ U) (hp : p ≤ 3+n) (hq : q ≤ 3+n)
    (load : (3+n)*U + p = 4*U + q) : n = 1 := by
  have := fullRoom hU hp hq load
  omega

/-- At a full checkpoint within a comparison, n counts the requests
in the two changing roles only. -/
theorem fullPair (hU : 6 ≤ U) (hp : p ≤ n) (hq : q ≤ n)
    (load : n*U + p = 2*U + q) : n = 2 ∧ p = q := by
  have he : (2+n)*U + p = 4*U + q := by rw [Nat.add_mul]; omega
  have := fullRoom hU (by omega) (by omega) he
  omega

/-- The first four changes alone force the bit equality. At this
point the short and tall roles have interchanged. The pair can already
be compared again if the two parts exchange their functions. -/
theorem four_changes {e₁ a₁ e₂ a₂ α ζ : Nat} (hU : 6 ≤ U)
    (ha : α ≤ a₁) (he : ζ ≤ e₁)
    (one : (3+e₁)*(U-1) ≤ 4*U)
    (two : (e₁+a₁)*U + (e₁-ζ) = 2*U + (a₁-α))
    (three : (2+e₂+a₁)*(U-1) ≤ 4*U)
    (four : (e₂+a₂)*U + a₂ = 2*U + e₂) :
    e₁ = 1 ∧ a₁ = 1 ∧ e₂ = 1 ∧ a₂ = 1 ∧ α = ζ := by
  have := capacity hU one
  have := capacity hU three
  have := fullPair hU (by omega) (by omega) two
  have := fullPair hU (by omega) (by omega) four
  omega

/-- The old pair and the unchanged roles are fixed when the first change
begins. Denote by e₁, e₂, e₃ the batch counts after changing E at steps
1, 3, 6, and by a₁, a₂, a₃ the counts after changing A at steps 2, 4,
5. The first batches contain ζ and α ones. We require fullness only
after changes 2, 4 and 6. At the ends of changes 1 and 3 we use only the
space occupied by the indicated requests at minimum height. -/
theorem six_changes {e₁ a₁ e₂ a₂ a₃ e₃ α ζ : Nat} (hU : 6 ≤ U)
    (ha : α ≤ a₁) (he : ζ ≤ e₁)
    (one : (3+e₁)*(U-1) ≤ 4*U)
    (two : (e₁+a₁)*U + (e₁-ζ) = 2*U + (a₁-α))
    (three : (2+e₂+a₁)*(U-1) ≤ 4*U)
    (four : (e₂+a₂)*U + a₂ = 2*U + e₂)
    (six : (e₃+a₃)*U + e₃ = 2*U + a₃) :
    e₁ = 1 ∧ a₁ = 1 ∧ e₂ = 1 ∧ a₂ = 1 ∧ a₃ = 1 ∧ e₃ = 1 ∧ α = ζ := by
  have := four_changes hU ha he one two three four
  have := fullPair hU (by omega) (by omega) six
  omega

/-- Complementing the two bits reverses the direction of comparison. -/
theorem complement {α ζ : Nat} (ha : α ≤ 1) (he : ζ ≤ 1) :
    (1-α ≤ 1-ζ ↔ ζ ≤ α) := by omega

/-- For equal bits there is enough room at each step. The two requests
can use opposite ends of the same interval of length 2U throughout. -/
theorem pair_placement {b : Nat} (hU : 6 ≤ U) (hb : b ≤ 1) :
    U+1-b + (U-1) ≤ 2*U ∧
    U+1-b + (U-1+b) = 2*U ∧
    U-1 + (U-1+b) ≤ 2*U ∧
    U-1 + (U+1) = 2*U ∧
    U-1 + (U-1) ≤ 2*U ∧
    U+1 + (U-1) = 2*U := by omega

/-- Consider a full gap containing at most four temporary requests of
height 6. Slot 2 uses only 5 and 7. At length 12 the first three slots
force a single survivor of height 5 or 7 at slot 3, with only 6s arriving. -/
theorem fullGap {G a r₁ r₂ r₃ r₄ s₃ s₄ t₂ t₃ : Nat}
    (ha : a ≤ 4) (pieces : G = 6*a)
    (first : G = 7*r₁ + 5*r₂ + 6*r₃ + 6*r₄)
    (second : G = 7*r₁ + 5*r₂ + 7*s₃ + 5*s₄)
    (third : G = 7*r₁ + 6*t₂ + 6*t₃ + 5*s₄) :
    G = 0 ∨ G = 24 := by
  have h : G = 0 ∨ G = 12 ∨ G = 24 := by
    have h' : G = 7*(r₁+s₃) + 5*(r₂+s₄) := by omega
    clear first second third
    have : r₁+s₃ = 0 ∨ r₁+s₃ = 1 ∨ r₁+s₃ = 2 ∨ r₁+s₃ = 3 := by omega
    rcases this with h | h | h | h <;> omega
  rcases h with h | h | h
  · exact .inl h
  · rw [h] at first second third
    have hr : r₁ = r₂ := by clear second third; omega
    have hs : r₁+s₄ = 1 := by clear first third; omega
    clear second first pieces
    by_cases hz : r₁ = 0 <;> omega
  · exact .inr h

/-- The common offset for touching walls, together with the single-block
gap lemma when one margin vanishes, suffices also across cuts. -/
theorem acrossCut {l₁ g₁ r₁ l₂ g₂ r₂ : Nat}
    (sum₁ : l₁ + g₁ + r₁ = 24) (sum₂ : l₂ + g₂ + r₂ = 24)
    (inside₁ : g₁ = 0 ∨ g₁ = 24) (inside₂ : g₂ = 0 ∨ g₂ = 24)
    (offset : g₁ = 0 → g₂ = 0 → l₁ = l₂)
    (left : l₂ = 0 → r₁ = 0 ∨ r₁ = 24)
    (right : r₁ = 0 → l₂ = 0 ∨ l₂ = 24) :
    r₁ + l₂ = 0 ∨ r₁ + l₂ = 24 := by
  omega

/-- Counting from the wall, block, run and test estimates. Three full
checkpoints per comparison give 42L+8 checkpoints including the four
initial slots and the four class changes. -/
theorem missingTriples {u D L F b runs R deficit : Nat}
    (hu : 1 ≤ u) (hL : L ≤ 2*u)
    (walls : F ≤ 4*u*D + 34)
    (blocks : b ≤ 6*F + 5*D + 34 + 4*u*D)
    (breaks : runs ≤ b + D + 1)
    (rooms : R ≤ b + 4*runs)
    (tests : deficit ≤ R + (42*L+8)*D) :
    R ≤ 169*u*D + 1194 ∧ deficit ≤ 269*u*D + 1194 := by
  have du : D ≤ u*D := Nat.le_mul_of_pos_left D hu
  have ld := Nat.mul_le_mul_right D hL
  rw [Nat.add_mul] at tests
  simp only [Nat.mul_assoc] at walls blocks tests ld ⊢
  omega

/-- A variant for sequences of four-change comparisons. If a sequence
has odd length, two final ordinary changes restore the original heights
with one more full checkpoint. The estimate takes the actual number of
required checkpoints as a parameter. -/
theorem countCost {u D L F b runs R deficit J : Nat}
    (hu : 1 ≤ u) (hL : L ≤ 2*u)
    (walls : F ≤ 4*u*D + 34)
    (blocks : b ≤ 6*F + 5*D + 34 + 4*u*D)
    (breaks : runs ≤ b + D + 1)
    (rooms : R ≤ b + 4*runs)
    (tests : deficit ≤ R + J*D) :
    R ≤ 169*u*D + 1194 ∧ deficit ≤ (169*u+J)*D + 1194 ∧
    (J ≤ 22*L+19 → deficit ≤ 232*u*D + 1194) := by
  have du : D ≤ u*D := Nat.le_mul_of_pos_left D hu
  have ld := Nat.mul_le_mul_right D hL
  rw [Nat.add_mul]
  simp only [Nat.mul_assoc] at walls blocks ld ⊢
  refine ⟨by omega, by omega, ?_⟩
  intro hj
  have hjd := Nat.mul_le_mul_right D hj
  rw [Nat.add_mul, Nat.mul_assoc] at hjd
  omega

end DSA.Hardness.Four
