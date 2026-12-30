/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBalance

@[expose] public section

/-!
# Doubling selected rows

Keep each marked row and also the second zero of every original 00.
The prefix length identity counts the cost including the two endpoints.
-/

namespace DSA.Join.Rows
open Tucker

def keep (b : ℕ → Bool) : ℕ → Bool
  | 0 => b 0
  | j+1 => b (j+1) || !(b j)

def stretch (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => stretch b j + if keep b j then 2 else 0

def digit (x : Bool) : ℕ := if x then 1 else 0

variable (b : ℕ → Bool)

theorem stretch_succ (j : ℕ) :
    stretch b (j+1) = stretch b j + if keep b j then 2 else 0 := rfl

theorem stretch_mono : Monotone (stretch b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [stretch_succ]
  exact Nat.le_add_right _ _

theorem retain {j : ℕ} (hj : b j = true) : keep b j = true := by
  cases j <;> simp [keep,hj]

theorem selected {j : ℕ} (hj : b j = true) :
    stretch b j + 2 = stretch b (j+1) := by rw [stretch_succ,retain b hj]; rfl

theorem adjacent (j : ℕ) : stretch b j + 2 ≤ stretch b (j+2) := by
  cases e : b j
  · have hh : keep b (j+1) = true := by simp [keep,e]
    rw [stretch_succ,hh]
    exact Nat.add_le_add_right (stretch_mono b (Nat.le_succ j)) _
  · rw [selected b e]
    exact stretch_mono b (Nat.le_succ _)

theorem retained (j k : ℕ) : stretch b j + 2*k ≤ stretch b (j+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc,← add_assoc]
    exact (Nat.add_le_add_right ih _).trans (adjacent b _)

theorem stretch_runs (j : ℕ) :
    stretch b (j+1) + runs b (j+1) = 2*j + 1 + digit (b 0) + digit (b j) := by
  induction j with
  | zero => cases e : b 0 <;> simp [stretch,keep,runs,digit,e]
  | succ j ih =>
    rw [stretch_succ,show runs b (j+2) = runs b (j+1) +
        if b j = b (j+1) then 0 else 1 from rfl,keep]
    cases e : b j <;> cases f : b (j+1) <;> simp [digit,e,f] at * <;> omega

theorem stretch_bound {n m : ℕ} (h : n ≤ runs b n + m) : stretch b n ≤ n+m+1 := by
  cases n with
  | zero => simp [stretch]
  | succ i =>
    have he := stretch_runs b i
    have hu (x) : digit x ≤ 1 := by cases x <;> decide
    have := hu (b i)
    have := hu (b 0)
    omega

end DSA.Join.Rows
