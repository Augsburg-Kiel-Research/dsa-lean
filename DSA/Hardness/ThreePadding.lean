/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Canonical
public import DSA.Hardness.FormulaGap
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Padding the matching instance to a square array

The least admissible side gives at most 32 rows per clause. The
first two possible sides, four and five, need a separate check.
For side at least six the previous square already gives the estimate.
The constant is attained by a single clause.
-/

namespace DSA.Hardness.Triples.ThreePadding
open Finset

def side (M : ℕ) := if M = 0 then 0 else Nat.sqrt ((21*M-1)/2) + 1
def extra (M : ℕ) := 2*(side M)^2 - 21*M
abbrev rows (M : ℕ) := 21*M + extra M
def bits (M : ℕ) := Nat.clog 2 (rows M)
def peak (M : ℕ) := 32*rows M

variable {M V b : ℕ} {β : ℝ}

theorem side_le_iff (M u : ℕ) : side M ≤ u ↔ 21*M ≤ 2*u^2 := by
  by_cases h : M = 0
  · simp [side,h]
  rw [side,ite_eq_right h,← Nat.lt_iff_add_one_le,Nat.sqrt_lt']
  omega

theorem side_ge (hM : 0 < M) : 4 ≤ side M := by
  by_contra! h
  have := (side_le_iff M 3).mp (by omega)
  omega

theorem rows_eq (M : ℕ) : rows M = 2*(side M)^2 :=
  Nat.add_sub_of_le ((side_le_iff M _).mp le_rfl)

theorem peak_eq (M : ℕ) : peak M = 64*(side M)^2 := by
  rw [peak,rows_eq,← Nat.mul_assoc]

theorem row_bounds (hM : 0 < M) : 21*M ≤ rows M ∧ rows M ≤ 32*M := by
  rw [rows_eq]
  refine ⟨(side_le_iff M _).mp le_rfl,?_⟩
  have low := side_ge hM
  have prev := mt (side_le_iff M (side M-1)).mpr (by omega)
  rcases Nat.exists_eq_succ_of_ne_zero (show side M ≠ 0 by omega) with ⟨k,hk⟩
  rw [hk,Nat.succ_sub_one] at prev
  rw [hk] at low ⊢
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk'
  · norm_num
    omega
  · norm_num
    omega
  · have bound : 21*(k+1)^2 ≤ 32*k^2 := by nlinarith
    change 2*(k+1)^2 ≤ _
    omega

theorem row_bounds_84 (hM : 0 < M) : 21*M ≤ rows M ∧ rows M ≤ 84*M := by
  have := row_bounds hM
  omega

theorem rows_pos (hM : 0 < M) : 0 < rows M := by have := row_bounds hM; omega

theorem peak_bounds (hM : 0 < M) : 672*M ≤ peak M ∧ peak M ≤ 1024*M := by
  have := row_bounds hM
  unfold peak
  omega

theorem size (M : ℕ) : 6*M+extra M ≤ rows M := by unfold rows; omega

variable (F : Formula M V)

theorem source (hb : F.Bounded b) :
    Source F b (values (extra M) F) (witnesses (extra M) F) :=
  canonical_source (extra M) F hb

theorem lists : Lists (values (extra M) F) (witnesses (extra M) F) :=
  canonical_lists (extra M) F

theorem cover : ∃ w : Fin (rows M) → ℕ, (∀ i, w i ≤ 2) ∧
    ∀ g x, (∑ i, if values (extra M) F g i = x then w i else 0) = 2 :=
  padded_cover (extra M) F

variable {F}

theorem perfect {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ B : Finset (Fin (rows M)), (∀ g, Set.InjOn (values (extra M) F g) ↑B) ∧
      B.card = 6*M+extra M :=
  padded_perfect (extra M) F ha

theorem deficit (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (B : Finset (Fin (rows M))) (hi : ∀ g, Set.InjOn (values (extra M) F g) ↑B) :
    fraction β 32 b * rows M ≤ ((6*M+extra M - B.card : ℕ) : ℝ) :=
  (source F hb).deficit (by decide : 0 < 32) (row_bounds hM).2 hβ bad B hi

theorem deficit_84 (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (B : Finset (Fin (rows M))) (hi : ∀ g, Set.InjOn (values (extra M) F g) ↑B) :
    fraction β 84 b * rows M ≤ ((6*M+extra M - B.card : ℕ) : ℝ) :=
  (source F hb).deficit (by decide : 0 < 84) (row_bounds_84 hM).2 hβ bad B hi

end DSA.Hardness.Triples.ThreePadding
