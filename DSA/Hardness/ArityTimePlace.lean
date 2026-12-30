/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTime

@[expose] public section

/-!
# Offsets for the long division

An ordinary division advances the head by 42 units. A final division
uses 63 units instead of 64. Its three children exactly fill the end
of the parent interval.
-/

namespace DSA.Hardness.Arity
open Spacing.Division (Kind)
open Spacing.Division.Kind
open Head.Timed (birth death start stop)

variable {r : ℕ}

private theorem block (i : Stage r) (k : Kind) :
    3*Spacing.Division.offset k + size i k ≤ 63+bonus i := by
  cases k <;> simp only [Spacing.Division.offset, size] <;> omega

theorem top (hr : 7 ≤ r ∧ r%2=1) (p : Piece r) : offset p + units p ≤ 21*r := by
  have := width hr
  rcases p with ⟨⟩ | i | ⟨i,k⟩
  · simp only [offset,units]; omega
  · simp only [offset,units,bonus]; split <;> omega
  · have h := block i k
    simp only [offset,units]
    unfold bonus at h
    split at h <;> omega

private def localEnd : Kind → ℕ
  | parent => 2
  | ten => 3
  | eleven => 4
  | three | four => 5
  | first | second | last => 6

private theorem truncate (i : Stage r) (k l : Kind)
    (ht : 5*i.val + birth k < death i l) : birth k < localEnd l := by
  have hb : birth k ≤ 5 := by cases k <;> decide
  cases l <;> simp only [localEnd, death] at * <;> omega

private theorem within_stage (i : Stage r) :
    ∀ k l : Kind, k ≠ l → birth k < localEnd l → birth l < localEnd k →
      3*Spacing.Division.offset k + size i k ≤ 3*Spacing.Division.offset l ∨
      3*Spacing.Division.offset l + size i l ≤ 3*Spacing.Division.offset k := by
  intro k l
  have h : bonus i ≤ 1 := by unfold bonus; split <;> omega
  cases k <;> cases l <;> simp [size,Spacing.Division.offset,birth,localEnd]

private theorem across_stages {i j : Stage r} (hij : i < j) {k l : Kind}
    (ht : 5*j.val + birth l < death i k) :
    42*i.val + 3*Spacing.Division.offset k + size i k ≤ 42*j.val + 3*Spacing.Division.offset l := by
  have hb : 1 ≤ birth l := by cases l <;> decide
  change i.val < j.val at hij
  cases k <;> simp only [death,Spacing.Division.offset,size] at * <;> omega

private theorem wait_bound (i j : Stage r) (k : Kind)
    (ht : 5*j.val + birth k < 5*i.val + 1) :
    42*j.val + 3*Spacing.Division.offset k + size j k ≤ 42*i.val + 22 := by
  have hb : 1 ≤ birth k := by cases k <;> decide
  have := block j k
  have h : bonus j ≤ 1 := by unfold bonus; split <;> omega
  omega

theorem separate (p q : Piece r) (hne : p ≠ q)
    (hpq : arrival p < leaving q) (hqp : arrival q < leaving p) :
    offset p + units p ≤ offset q ∨ offset q + units q ≤ offset p := by
  simp only [arrival,leaving,Nat.add_lt_add_iff_left] at hpq hqp
  rcases p with ⟨⟩ | i | ⟨i,k⟩ <;> rcases q with ⟨⟩ | j | ⟨j,l⟩ <;>
    simp only [start,stop,offset,units] at hpq hqp ⊢
  · exact (hne rfl).elim
  · omega
  · have : 1 ≤ birth l := by cases l <;> decide
    omega
  · omega
  · have : i ≠ j := fun e => hne (by rw [e])
    have h₁ : bonus i ≤ 1 := by unfold bonus; split <;> omega
    have h₂ : bonus j ≤ 1 := by unfold bonus; split <;> omega
    omega
  · exact Or.inr (wait_bound i j l hqp)
  · have : 1 ≤ birth k := by cases k <;> decide
    omega
  · exact Or.inl (wait_bound j i k hpq)
  · rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inl (across_stages h hqp)
    · have diff : k ≠ l := fun e => hne (by rw [e])
      have := within_stage i k l diff (truncate i k l hpq) (truncate i l k hqp)
      omega
    · exact Or.inr (across_stages h hpq)

end DSA.Hardness.Arity
