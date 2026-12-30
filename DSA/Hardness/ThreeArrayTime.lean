/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeGapsGeometry
public import DSA.Hardness.SpliceLoad
public import DSA.Hardness.Embed
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
## The three-height array calendar

Rows and columns are numbered from zero. The initial slot is followed
by one replacement per row, the complete suffix, a snapshot of the
new column requests, and one replacement per column. A wall is
indexed by its row and column and persists across the whole suffix.
-/

namespace DSA.Hardness.Three.Array

abbrev Row (u : ℕ) := Fin (2*u)
abbrev Cell (u : ℕ) := Row u × Row u
abbrev Block (u : ℕ) := Row u × Fin u
abbrev Long (u : ℕ) := {b : Block u // b.1.val ≠ 0 ∨ b.2.val ≠ 0}

abbrev Job (u : ℕ) (I : Type) :=
  Block u ⊕ Cell u ⊕ (Cell u × Bool) ⊕ I ⊕ (Cell u × Bool) ⊕ Long u ⊕ (Bool × Fin 3)

variable {u : ℕ} {I : Type}

def initial (b : Block u) : Job u I := .inl b
def wall (c : Cell u) : Job u I := .inr (.inl c)
def temp (x : Cell u × Bool) : Job u I := .inr (.inr (.inl x))
def test (i : I) : Job u I := .inr (.inr (.inr (.inl i)))
def late (x : Cell u × Bool) : Job u I := .inr (.inr (.inr (.inr (.inl x))))
def final (b : Long u) : Job u I := .inr (.inr (.inr (.inr (.inr (.inl b)))))
def edge (x : Bool × Fin 3) : Job u I := .inr (.inr (.inr (.inr (.inr (.inr x)))))

def small (k : Bool) : ℕ := if k then 6 else 5
def edgeSize (k : Fin 3) : ℕ := if k = 2 then 6 else 5

variable (u) (S : Prefix I)

def beginTests (u : ℕ) := 2*u+1
def afterTests := beginTests u + (S.T+1)

def start : Job u I → ℕ
  | .inl _ => 0
  | .inr (.inl c) => c.1.val+1
  | .inr (.inr (.inl x)) => x.1.1.val+1
  | .inr (.inr (.inr (.inl i))) => beginTests u + S.start i
  | .inr (.inr (.inr (.inr (.inl _)))) => afterTests u S
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => afterTests u S + b.val.1.val+1
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => afterTests u S + 1

def stop : Job u I → ℕ
  | .inl b => b.1.val+1
  | .inr (.inl c) => afterTests u S + c.2.val+1
  | .inr (.inr (.inl _)) => beginTests u
  | .inr (.inr (.inr (.inl i))) => beginTests u + S.stop i
  | .inr (.inr (.inr (.inr (.inl x)))) => afterTests u S + x.1.2.val+1
  | .inr (.inr (.inr (.inr (.inr _)))) => afterTests u S + 2*u+1

def height : Job u I → ℕ
  | .inl _ => 32
  | .inr (.inl _) => 5
  | .inr (.inr (.inl x)) => small x.2
  | .inr (.inr (.inr (.inl i))) => S.height i
  | .inr (.inr (.inr (.inr (.inl x)))) => small x.2
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 32
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => edgeSize x.2

def tape (u : ℕ) (hu : 0 < u) (S : Prefix I) : Prefix (Job u I) where
  T := afterTests u S + 2*u
  start := start u S
  stop := stop u S
  height := height u S
  red _ := false
  valid := by
    rintro (b | c | x | i | x | b | x)
    · exact Nat.zero_lt_succ _
    · simp only [start, stop, afterTests, beginTests]; omega
    · simp only [start, stop, beginTests]; omega
    · exact Nat.add_lt_add_left (S.valid i) _
    · simp only [start, stop]; omega
    · simp only [start, stop]; omega
    · simp only [start, stop]; omega
  pos := by
    rintro (b | c | x | i | x | b | x)
    · exact (by decide : 0 < 32)
    · exact (by decide : 0 < 5)
    · simp only [height, small]; split <;> decide
    · exact S.pos i
    · simp only [height, small]; split <;> decide
    · exact (by decide : 0 < 32)
    · simp only [height, edgeSize]; split <;> decide
  endBy := by
    rintro (b | c | x | i | x | b | x)
    · simp only [stop]; omega
    · simp only [stop]; omega
    · simp only [stop, afterTests]; omega
    · have := S.endBy i
      simp only [stop, afterTests]; omega
    · simp only [stop]; omega
    · exact le_rfl
    · exact le_rfl

variable {u} (hu : 0 < u)

theorem initial_active (b : Block u) (t : ℕ) :
    (tape u hu S).Active (initial b) t ↔ t ≤ b.1.val := by
  change (0 ≤ t ∧ t < b.1.val+1) ↔ _
  omega

theorem wall_active (c : Cell u) (t : ℕ) :
    (tape u hu S).Active (wall c) t ↔ c.1.val < t ∧ t ≤ afterTests u S + c.2.val := by
  change (c.1.val+1 ≤ t ∧ t < afterTests u S + c.2.val+1) ↔ _
  omega

theorem temp_active (x : Cell u × Bool) (t : ℕ) :
    (tape u hu S).Active (temp x) t ↔ x.1.1.val < t ∧ t ≤ 2*u := by
  change (x.1.1.val+1 ≤ t ∧ t < 2*u+1) ↔ _
  omega

theorem test_active (i : I) (t : ℕ) :
    (tape u hu S).Active (test i) (beginTests u+t) ↔ S.Active i t := by
  change (beginTests u+S.start i ≤ beginTests u+t ∧ beginTests u+t < beginTests u+S.stop i) ↔ _
  unfold Prefix.Active
  omega

theorem late_active (x : Cell u × Bool) (t : ℕ) :
    (tape u hu S).Active (late x) t ↔
      afterTests u S ≤ t ∧ t ≤ afterTests u S+x.1.2.val := by
  change (afterTests u S ≤ t ∧ t < afterTests u S+x.1.2.val+1) ↔ _
  omega

theorem final_active (b : Long u) (t : ℕ) :
    (tape u hu S).Active (final b) t ↔
      afterTests u S+b.val.1.val < t ∧ t ≤ afterTests u S+2*u := by
  change (afterTests u S+b.val.1.val+1 ≤ t ∧ t < afterTests u S+2*u+1) ↔ _
  omega

theorem edge_active (x : Bool × Fin 3) (t : ℕ) :
    (tape u hu S).Active (edge x) t ↔
      afterTests u S < t ∧ t ≤ afterTests u S+2*u := by
  change (afterTests u S+1 ≤ t ∧ t < afterTests u S+2*u+1) ↔ _
  omega

end DSA.Hardness.Three.Array
