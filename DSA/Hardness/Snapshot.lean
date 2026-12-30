/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Calendar

@[expose] public section

/-!
# Reading the last replacement of a role

A rank keeps the job created at the most recent replacement of its
role. The recursion below follows all changes through the specified
step, stopping at the end of the calendar.
-/

namespace DSA.Hardness.Calendar

variable {m : ℕ} (C : Calendar m)

/-- The job at rank x of role a after step n. -/
def current : ℕ → Fin 4 → Fin m → C.Job
  | 0, a, x => ⟨(⟨0, by omega⟩,a,x), C.initial a⟩
  | n+1, a, x =>
    if h : n+1 ≤ C.last ∧ C.replace (n+1) a = true then
      ⟨(⟨n+1, by omega⟩,a,x), h.2⟩
    else current n a x

@[simp] theorem role_current (n : ℕ) (a : Fin 4) (x : Fin m) :
    C.role (C.current n a x) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [current]
    split
    · rfl
    · exact ih

@[simp] theorem rank_current (n : ℕ) (a : Fin 4) (x : Fin m) :
    C.rank (C.current n a x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [current]
    split
    · rfl
    · exact ih

theorem step_current_le (n : ℕ) (a : Fin 4) (x : Fin m) :
    C.step (C.current n a x) ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [current]
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

theorem current_eq (n : ℕ) (hn : n ≤ C.last) (a : Fin 4) (x : Fin m)
    (hr : C.replace n a = true) : C.step (C.current n a x) = n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [current, dite_eq_left (And.intro hn hr)]
    rfl

theorem current_stay (n : ℕ) (a : Fin 4) (x : Fin m)
    (hr : C.replace (n+1) a = false) : C.current (n+1) a x = C.current n a x := by
  rw [current, dite_eq_right (by simp [hr])]

/-- Every step replacing this role through n is no later than the
creation of the current job. -/
theorem step_current_max (n : ℕ) (a : Fin 4) (x : Fin m) {k : ℕ}
    (hk : k ≤ n) (hl : k ≤ C.last) (hr : C.replace k a = true) :
    k ≤ C.step (C.current n a x) := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [current]
    split
    · exact hk
    · rename_i h
      apply ih
      by_contra hn
      have e : k = n+1 := by omega
      subst k
      exact h ⟨hl,hr⟩

theorem current_injective (n : ℕ) :
    Function.Injective (fun p : Fin 4 × Fin m => C.current n p.1 p.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  exact Prod.ext (by simpa using congrArg C.role h) (by simpa using congrArg C.rank h)

end DSA.Hardness.Calendar
