/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadTime
public import DSA.Bounds

@[expose] public section

/-!
# A peak-height placement of the timed head prefix

The initial head occupies the first seven units. Waiting requests
occupy successive intervals of fourteen units. In round i the division
starts at address 14i. Of its requests only the first and last children
can persist into a later round, and both lie below address 14(i+1).
-/

namespace DSA.Hardness.Head.Timed

open Spacing.Division (Kind size offset)
open Spacing.Division.Kind

variable {a h : ℕ}

private theorem block (k : Kind) : offset k + size k ≤ 21 := by
  cases k <;> decide

theorem home_top (j : Id h) : home j + units j ≤ (2*h+1)*7 := by
  rcases j with ⟨⟩ | i | ⟨i,k⟩
  · simp only [home, units]; omega
  · simp only [home, units]; omega
  · have := block k
    simp only [home, units]
    omega

/-- Truncate a request at the end of its five-slot round. This preserves
all intersections with the other requests born in the same round. -/
private def localEnd : Kind → ℕ
  | parent => 2
  | ten => 3
  | eleven => 4
  | three | four => 5
  | first | second | last => 6

private theorem truncate (i : Fin h) (k l : Kind)
    (ht : 5*i.val + birth k < death i l) : birth k < localEnd l := by
  have hb : birth k ≤ 5 := by cases k <;> decide
  cases l <;> simp only [localEnd, death] at * <;> omega

private theorem within_round :
    ∀ k l : Kind, k ≠ l → birth k < localEnd l → birth l < localEnd k →
      offset k + size k ≤ offset l ∨ offset l + size l ≤ offset k := by
  intro k l
  cases k <;> cases l <;> decide

private theorem across_rounds {i j : Fin h} (hij : i < j) {k l : Kind}
    (ht : 5*j.val + birth l < death i k) :
    14*i.val + offset k + size k ≤ 14*j.val + offset l := by
  have hb : 1 ≤ birth l := by cases l <;> decide
  cases k <;> simp only [death, offset, size] at * <;> omega

private theorem waiting (i j : Fin h) (k : Kind)
    (ht : 5*j.val + birth k < 5*i.val + 1) :
    14*j.val + offset k + size k ≤ 14*i.val + 7 := by
  have hb : 1 ≤ birth k := by cases k <;> decide
  have := block k
  omega

/-- Any two intersecting lifetimes have disjoint home intervals. -/
theorem home_separate (i j : Id h) (hne : i ≠ j)
    (hij : start i < stop j) (hji : start j < stop i) :
    home i + units i ≤ home j ∨ home j + units j ≤ home i := by
  rcases i with ⟨⟩ | i | ⟨i,k⟩ <;> rcases j with ⟨⟩ | j | ⟨j,l⟩ <;>
    simp only [start, stop, home, units] at hij hji ⊢
  · exact (hne rfl).elim
  · omega
  · have : 1 ≤ birth l := by cases l <;> decide
    omega
  · omega
  · have : i ≠ j := fun e => hne (by rw [e])
    omega
  · exact Or.inr (waiting i j l hji)
  · have : 1 ≤ birth k := by cases k <;> decide
    omega
  · exact Or.inl (waiting j i k hij)
  · rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inl (across_rounds h hji)
    · have diff : k ≠ l := fun e => hne (by rw [e])
      have := within_round k l diff (truncate i k l hij) (truncate i l k hji)
      omega
    · exact Or.inr (across_rounds h hij)

/-- One feasible bottom address per request throughout its lifetime. -/
theorem intended (h : ℕ) {a : ℕ} (ha : 0 < a) :
    (input h ha).Fits (fun j => ((home j * a : ℕ) : ℝ)) (peak h a) := by
  apply (integral h ha).fits (ids := Finset.univ.toList) (x := fun j => home j * a)
    (by simp)
  constructor
  · intro j _
    unfold height peak
    rw [← Nat.add_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right a (home_top j)
  · intro i _ j _ hne meet
    have e : start i < stop j ∧ start j < stop i := by
      simpa only [Instance.Meet, input, Nat.cast_lt] using meet
    unfold height
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact (home_separate i j hne e.1 e.2).imp (Nat.mul_le_mul_right a)
      (Nat.mul_le_mul_right a)

theorem peak_upper (h : ℕ) {a : ℕ} (ha : 0 < a) :
    (input h ha).peak ≤ (peak h a : ℚ) := by
  exact_mod_cast (intended h ha).peak_le

end DSA.Hardness.Head.Timed
