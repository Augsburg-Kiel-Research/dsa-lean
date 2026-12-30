/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Embed
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
## Bisecting only the test requests

Each suffix job gives two labels with half its original height and
exactly its lifetime. Prefix jobs retain their heights and their
departure times in the spliced instance. These operations preserve
the load at every rational time.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J I : Type} (P : Prefix J) (S : Prefix I)

def bisect : Instance (J ⊕ (I × Fin 2)) where
  start i := (P.splice S).input.start (Sum.map id Prod.fst i)
  stop i := (P.splice S).input.stop (Sum.map id Prod.fst i)
  height := Sum.elim (fun j => (P.height j : ℚ)) (fun u => (S.height u.1 : ℚ)/2)
  valid i := (P.splice S).input.valid _
  pos := by
    rintro (j | u)
    · exact P.input.pos j
    · exact div_pos (S.input.pos u.1) (by decide)

@[simp] theorem bisect_start (i : J ⊕ (I × Fin 2)) :
    (P.bisect S).start i = (P.splice S).input.start (Sum.map id Prod.fst i) := rfl

@[simp] theorem bisect_stop (i : J ⊕ (I × Fin 2)) :
    (P.bisect S).stop i = (P.splice S).input.stop (Sum.map id Prod.fst i) := rfl

@[simp] theorem bisect_left (j : J) : (P.bisect S).height (.inl j) = P.height j := rfl

@[simp] theorem bisect_right (u : I × Fin 2) :
    (P.bisect S).height (.inr u) = (S.height u.1 : ℚ)/2 := rfl

section Load
variable [Fintype J] [Fintype I]

theorem bisect_load (t : ℚ) : (P.bisect S).load t = (P.splice S).input.load t := by
  simp only [Instance.load, Instance.live, sum_filter, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  let X := (P.splice S).input
  let a := if X.Active (.inr i) t then X.height (.inr i)/2 else 0
  change a + a = if X.Active (.inr i) t then X.height (.inr i) else 0
  unfold a
  split <;> ring

theorem bisect_peak : (P.bisect S).peak = (P.splice S).input.peak := by
  apply le_antisymm
  · apply Instance.peak_le
    intro t
    rw [bisect_load]
    exact (P.splice S).input.load_le_peak t
  · apply Instance.peak_le
    intro t
    rw [← bisect_load]
    exact (P.bisect S).load_le_peak t

end Load

/-- At double scale the prefix is doubled and each suffix copy has
the original integral height. -/
def doubled : Prefix J where
  T := P.T
  start := P.start
  stop := P.stop
  height j := 2*P.height j
  red := P.red
  valid := P.valid
  pos j := Nat.mul_pos (by decide) (P.pos j)
  endBy := P.endBy

def twins : Prefix (I × Fin 2) where
  T := S.T
  start u := S.start u.1
  stop u := S.stop u.1
  height u := S.height u.1
  red u := S.red u.1
  valid u := S.valid u.1
  pos u := S.pos u.1
  endBy u := S.endBy u.1

theorem doubled_packed {y : J → ℕ} {K : ℕ} (hp : P.Packed y K) :
    P.doubled.Packed (fun j => 2*y j) (2*K) := by
  refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro j
    rw [P.doubled.integral j, Rat.cast_natCast]
    have h : 2*y j + P.doubled.height j ≤ 2*K := by
      change 2*y j + 2*P.height j ≤ 2*K
      have := hp.top_nat j
      omega
    exact_mod_cast h
  · intro i j ne meet
    have sep := hp.sep i j ne meet
    rw [P.integral i, P.integral j, Rat.cast_natCast, Rat.cast_natCast] at sep
    rw [P.doubled.integral i, P.doubled.integral j, Rat.cast_natCast, Rat.cast_natCast]
    have h : y i + P.height i ≤ y j ∨ y j + P.height j ≤ y i := by exact_mod_cast sep
    have hh : 2*y i + P.doubled.height i ≤ 2*y j ∨
        2*y j + P.doubled.height j ≤ 2*y i := by
      simp only [doubled]
      omega
    exact_mod_cast hh

theorem doubled_grid {y : J → ℕ} {w : ℕ} (hg : P.Grid w y) :
    P.doubled.Grid (2*w) (fun j => 2*y j) := by
  intro j
  obtain ⟨n,he,hr⟩ := hg j
  exact ⟨n, by dsimp only; rw [he]; ring, hr⟩

theorem doubled_uniform {w : ℕ} (hu : P.Uniform w) :
    P.doubled.Uniform (2*w) :=
  fun j => congrArg (2*·) (hu j)

/-- Divide the integral witness by two. Separation is inherited even
for a pair consisting of the two halves of one request. -/
theorem bisect_of_doubled {y : J ⊕ (I × Fin 2) → ℕ} {K : ℕ}
    (hp : (P.doubled.splice S.twins).Packed y (2*K)) :
    (P.bisect S).Feasible (K : ℝ) := by
  let X := P.bisect S
  let Y := (P.doubled.splice S.twins).input
  have scale (i) : (Y.height i : ℝ) = 2*(X.height i : ℝ) := by
    rcases i with j | u
    · change ((((2*P.height j : ℕ) : ℚ) : ℝ)) = 2*(((P.height j : ℕ) : ℚ) : ℝ)
      simp
    · change (((S.height u.1 : ℕ) : ℚ) : ℝ) = 2*((((S.height u.1 : ℕ) : ℚ)/2 : ℚ) : ℝ)
      push_cast
      ring
  have starts (i) : X.start i = Y.start i := by cases i <;> rfl
  have stops (i) : X.stop i = Y.stop i := by cases i <;> rfl
  refine ⟨fun i => (y i : ℝ)/2, Nat.cast_nonneg _,
    fun i => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_, ?_⟩
  · intro i
    have h : (y i : ℝ) + (Y.height i : ℝ) ≤ ((2*K : ℕ) : ℝ) := hp.top i
    rw [scale, Nat.cast_mul, Nat.cast_ofNat] at h
    change (y i : ℝ)/2 + (X.height i : ℝ) ≤ K
    linarith
  · intro i j ne meet
    have hm : Y.Meet i j := by
      change X.Meet i j at meet
      rwa [Instance.Meet, starts, starts, stops, stops] at meet
    have sep : (y i : ℝ) + Y.height i ≤ y j ∨ (y j : ℝ) + Y.height j ≤ y i :=
      hp.sep i j ne hm
    rw [scale, scale] at sep
    change (y i : ℝ)/2 + X.height i ≤ (y j : ℝ)/2 ∨
      (y j : ℝ)/2 + X.height j ≤ (y i : ℝ)/2
    rcases sep with h | h
    · left; linarith
    · right; linarith

end DSA.Hardness.Prefix
