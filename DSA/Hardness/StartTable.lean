/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Address
public import DSA.Hardness.Spacing
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace DSA.Hardness.StartTable
open Finset

/-!
## The eight initial checkpoints

Rows and roles are numbered from zero. The first four rows force one
request of each role in a full room. Rows 4 to 7 restore the normal
heights in order. The table gives the current height and bottom address
of every role, including the roles that persist from the preceding row.
-/

/-- A true entry issues a whole new batch of this role. -/
def replace (n : ℕ) (a : Fin 4) : Bool :=
  match a with
  | 0 => decide (n = 0 ∨ n = 4)
  | 1 => decide (n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 5)
  | 2 => decide (n ≤ 3 ∨ n = 6)
  | 3 => decide (n ≤ 1 ∨ n = 7)

def height (U n : ℕ) (a : Fin 4) : ℕ :=
  match a with
  | 0 => if n < 4 then U+1 else U
  | 1 => if n < 5 ∧ n ≠ 2 then U-1 else U
  | 2 => if 0 < n ∧ n < 6 ∧ n ≠ 2 then U+1 else U
  | 3 => if 0 < n ∧ n < 7 then U-1 else U

/-- At checkpoints 4 and 6 one unit is free between the two roles
of the pair being restored. -/
def offset (U n : ℕ) (a : Fin 4) : ℕ :=
  match a with
  | 0 => 0
  | 1 => if n < 5 then U+1 else U
  | 2 => if n = 2 then 2*U+1 else 2*U
  | 3 => if 0 < n ∧ n < 7 then 3*U+1 else 3*U

theorem initial (a : Fin 4) : replace 0 a = true := by
  fin_cases a <;> rfl

theorem single {n : ℕ} (hn : 4 ≤ n) (a : Fin 4) :
    replace n a = true ↔ a.val + 4 = n := by
  fin_cases a <;> simp [replace] <;> omega

theorem single_update {n : ℕ} (hn : 4 ≤ n) (ht : n < 8) :
    ∃! a : Fin 4, replace n a = true := by
  refine ⟨⟨n-4,by omega⟩, (single hn _).mpr (by simp; omega), ?_⟩
  intro b hb
  have := (single hn b).mp hb
  apply Fin.ext
  simp only
  omega

theorem no_update {n : ℕ} (hn : 8 ≤ n) (a : Fin 4) : replace n a = false := by
  rw [← Bool.not_eq_true, single (by omega)]
  omega

/-- The first four rows issue 4+2+2+2 batches and the next four issue
one each. -/
theorem count : (∑ n ∈ range 8, (univ.filter (fun a : Fin 4 => replace n a)).card) = 14 := by
  decide

theorem normal (U : ℕ) {n : ℕ} (hn : 7 ≤ n) (a : Fin 4) :
    height U n a = U ∧ offset U n a = a.val*U := by
  fin_cases a <;> simp [height, offset] <;> omega

theorem bounds (U n : ℕ) (a : Fin 4) :
    U-1 ≤ height U n a ∧ height U n a ≤ U+1 := by
  fin_cases a <;> simp [height] <;> split_ifs <;> omega

theorem unchanged (U n : ℕ) (a : Fin 4) (ha : replace (n+1) a = false) :
    height U (n+1) a = height U n a ∧ offset U (n+1) a = offset U n a := by
  fin_cases a <;> simp [replace, height, offset] at ha ⊢ <;> split_ifs <;> omega

variable {U : ℕ}

theorem inside (hU : 6 ≤ U) (n : ℕ) (a : Fin 4) :
    offset U n a + height U n a ≤ 4*U := by
  fin_cases a <;> simp [offset, height] <;> split_ifs <;> omega

theorem ordered (hU : 6 ≤ U) (n : ℕ) {a b : Fin 4} (hlt : a < b) :
    offset U n a + height U n a ≤ offset U n b := by
  fin_cases a <;> fin_cases b <;> first | (exfalso; exact (by decide : ¬ _ < _) hlt) |
    (simp [offset, height]; split_ifs <;> omega)

theorem apart (hU : 6 ≤ U) (n : ℕ) (a b : Fin 4) (hne : a ≠ b) :
    Spacing.Separate (offset U n a) (height U n a) (offset U n b) (height U n b) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inl (ordered hU n h)
  · exact .inr (ordered hU n h)

theorem total (hU : 6 ≤ U) (n : ℕ) : (∑ a, height U n a) ≤ 4*U := by
  rw [Fin.sum_univ_four]
  simp [height]
  split_ifs <;> omega

theorem full (hU : 6 ≤ U) {n : ℕ} (hn : n < 4) : (∑ a, height U n a) = 4*U := by
  rw [Fin.sum_univ_four]
  simp [height]
  split_ifs <;> omega

/-- Fullness at rows 0 through 3 forces one request per role at row 3.
Only the counts of batches that were not replaced are carried over. -/
theorem roles (hU : 6 ≤ U) (c : ℕ → Fin 4 → ℕ)
    (full : ∀ n, n < 4 → (∑ a, c n a * height U n a) = 4*U)
    (stay : ∀ n, n < 3 → ∀ a, replace (n+1) a = false → c (n+1) a = c n a) :
    ∀ a, c 3 a = 1 := by
  have sub (j : ℕ) : j*(U-1)+j = j*U := by rw [← Nat.mul_succ, show (U-1).succ = U by omega]
  have h₀ := full 0 (by decide)
  have h₁ := full 1 (by decide)
  have h₂ := full 2 (by decide)
  have h₃ := full 3 (by decide)
  rw [Fin.sum_univ_four] at h₀ h₁ h₂ h₃
  change c 0 0*(U+1) + c 0 1*(U-1) + c 0 2*U + c 0 3*U = 4*U at h₀
  change c 1 0*(U+1) + c 1 1*(U-1) + c 1 2*(U+1) + c 1 3*(U-1) = 4*U at h₁
  change c 2 0*(U+1) + c 2 1*U + c 2 2*U + c 2 3*(U-1) = 4*U at h₂
  change c 3 0*(U+1) + c 3 1*(U-1) + c 3 2*(U+1) + c 3 3*(U-1) = 4*U at h₃
  have r₁ : c 1 0 = c 0 0 := stay 0 (by decide) 0 rfl
  have r₂ : c 2 0 = c 0 0 := (stay 1 (by decide) 0 rfl).trans r₁
  have r₃ : c 3 0 = c 0 0 := (stay 2 (by decide) 0 rfl).trans r₂
  have s₂ : c 2 3 = c 1 3 := stay 1 (by decide) 3 rfl
  have s₃ : c 3 3 = c 1 3 := (stay 2 (by decide) 3 rfl).trans s₂
  rw [r₁, show c 1 1 = c 0 1 from stay 0 (by decide) 1 rfl] at h₁
  rw [r₂, s₂] at h₂
  rw [r₃, s₃] at h₃
  simp only [Nat.mul_add, Nat.mul_one] at h₀ h₁ h₂ h₃
  have := sub (c 0 1)
  have := sub (c 1 3)
  have := sub (c 3 1)
  have init := Address.initialization
    (a := c 0 0) (b := c 0 1) (c := c 0 2) (d := c 0 3)
    (e := c 1 2) (f := c 1 3) (g := c 2 1) (h := c 2 2) (i := c 3 1) (j := c 3 2)
    hU (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)
      (by simp only [Nat.add_mul]; omega) (by simp only [Nat.add_mul]; omega)
  intro a
  fin_cases a
  · exact r₃.trans init.1
  · exact init.2.1
  · exact init.2.2.1
  · exact s₃.trans init.2.2.2

end DSA.Hardness.StartTable
