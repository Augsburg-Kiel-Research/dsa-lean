/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Swap
public import DSA.Hardness.Calendar
public import DSA.Hardness.Spacing
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Initializing four roles with two heights

Row zero introduces all roles. Each pair of subsequent rows shrinks
a tall batch and then grows the adjacent short batch. The left indices
of the eight pairs, numbered from zero, are 0, 2, 1, 1, 2, 0, 1, 1.
-/

namespace DSA.Hardness.SwapTable
open Finset

def role (n : ℕ) : Fin 4 :=
  if n = 1 ∨ n = 12 then 0
  else if n = 2 ∨ n = 5 ∨ n = 8 ∨ n = 11 ∨ n = 14 ∨ n = 15 then 1
  else if n = 4 ∨ n = 9 then 3
  else 2

def replace (n : ℕ) (a : Fin 4) : Bool :=
  decide (n = 0 ∨ n < 17 ∧ a = role n)

/-- The extra unit of a tall batch, recorded also at the intermediate rows. -/
def bonus (n : ℕ) (a : Fin 4) : ℕ :=
  match a with
  | 0 => if n = 0 ∨ 12 ≤ n then 1 else 0
  | 1 => if 2 ≤ n ∧ n < 5 ∨ 8 ≤ n ∧ n < 11 ∨ n = 14 then 1 else 0
  | 2 => if n < 3 ∨ n = 6 ∨ 10 ≤ n ∧ n < 13 ∨ 16 ≤ n then 1 else 0
  | 3 => if 4 ≤ n ∧ n < 9 then 1 else 0

/-- Extra units below a role, including any unit freed by the shrinking batch. -/
def shift (n : ℕ) (a : Fin 4) : ℕ :=
  match a with
  | 0 => 0
  | 1 => if 2 ≤ n ∧ n < 11 then 0 else 1
  | 2 => if n = 6 then 0 else if 13 ≤ n ∧ n < 16 then 2 else 1
  | 3 => if 4 ≤ n ∧ n < 9 then 1 else 2

def height (h n : ℕ) (a : Fin 4) := h + bonus n a

def offset (h n : ℕ) (a : Fin 4) := a.val*h + shift n a

def base (h : ℕ) (a : Fin 4) := height h 0 a

def origin (h : ℕ) (a : Fin 4) := offset h 0 a

theorem initial (a : Fin 4) : replace 0 a = true := by simp [replace]

theorem single {n : ℕ} (hn : 0 < n) (ht : n < 17) (a : Fin 4) :
    replace n a = true ↔ a = role n := by simp [replace, hn.ne', ht]

theorem single_update {n : ℕ} (hn : 0 < n) (ht : n < 17) :
    ∃! a : Fin 4, replace n a = true :=
  ⟨role n, (single hn ht _).mpr rfl, fun a => (single hn ht a).mp⟩

theorem no_update {n : ℕ} (hn : 17 ≤ n) (a : Fin 4) : replace n a = false := by
  simp [replace, Nat.not_lt.mpr hn, show n ≠ 0 by omega]

theorem count : (∑ n ∈ range 17, (univ.filter (fun a : Fin 4 => replace n a)).card) = 20 := by
  decide

theorem normal (h : ℕ) {n : ℕ} (hn : 16 ≤ n) (a : Fin 4) :
    height h n a = base h a ∧ offset h n a = origin h a := by
  fin_cases a <;> simp [base, origin, height, offset, bonus, shift] <;>
    first | omega | (split_ifs <;> omega)

theorem height_end (h : ℕ) (a : Fin 4) : height h 16 a = base h a :=
  (normal h le_rfl a).1

theorem offset_end (h : ℕ) (a : Fin 4) : offset h 16 a = origin h a :=
  (normal h le_rfl a).2

theorem bounds (h n : ℕ) (a : Fin 4) : h ≤ height h n a ∧ height h n a ≤ h+1 := by
  fin_cases a <;> simp [height, bonus] <;> split_ifs <;> omega

theorem unchanged (h n : ℕ) (a : Fin 4) (ha : replace (n+1) a = false) :
    height h (n+1) a = height h n a ∧ offset h (n+1) a = offset h n a := by
  by_cases hn : 16 ≤ n
  · rw [(normal h hn a).1, (normal h hn a).2]
    exact normal h (by omega) a
  have step : ∀ i : Fin 16, ∀ b : Fin 4, replace (i.val+1) b = false →
      bonus (i.val+1) b = bonus i.val b ∧ shift (i.val+1) b = shift i.val b := by decide
  obtain ⟨he,ho⟩ := step ⟨n,by omega⟩ a ha
  exact ⟨congrArg (h + ·) he, congrArg (a.val*h + ·) ho⟩

variable {h : ℕ}

theorem inside (hh : 3 ≤ h) (n : ℕ) (a : Fin 4) :
    offset h n a + height h n a ≤ 4*h+2 := by
  fin_cases a <;> simp [offset,height,shift,bonus] <;> split_ifs <;> omega

theorem ordered (hh : 3 ≤ h) (n : ℕ) {a b : Fin 4} (hlt : a < b) :
    offset h n a + height h n a ≤ offset h n b := by
  fin_cases a <;> fin_cases b <;> first | (exfalso; exact (by decide : ¬ _ < _) hlt) |
    (simp [offset,height,shift,bonus]; split_ifs <;> omega)

theorem apart (hh : 3 ≤ h) (n : ℕ) (a b : Fin 4) (hne : a ≠ b) :
    Spacing.Separate (offset h n a) (height h n a) (offset h n b) (height h n b) := by
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact .inl (ordered hh n lt)
  · exact .inr (ordered hh n gt)

theorem total (h n : ℕ) : (∑ a, height h n a) ≤ 4*h+2 := by
  rw [Fin.sum_univ_four]
  simp [height,bonus]
  split_ifs <;> omega

theorem full (h j : ℕ) : (∑ a, height h (2*j) a) = 4*h+2 := by
  rw [Fin.sum_univ_four]
  simp [height,bonus]
  split_ifs <;> omega

end DSA.Hardness.SwapTable
