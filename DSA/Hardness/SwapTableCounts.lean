/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SwapTable
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiplicities in the two-height initialization

In a comparison the two participating roles exchange their counts.
The unchanged roles are named x and y, with x short and y tall.
Only the middle row of each comparison uses an inequality.
-/

namespace DSA.Hardness.SwapTable
open Finset

variable {h w : ℕ}

private def Rule (h w : ℕ) : Prop :=
  ∀ x y s t s' t' : ℕ, h*(x+s)+(h+1)*(y+t) = w →
    h*(x+s+s')+(h+1)*y ≤ w → h*(x+s')+(h+1)*(y+t') = w →
    s' = s ∧ t' = t ∧ s ≤ t

private abbrev Shape (n : ℕ) (a b x y : Fin 4) (u v : ℕ) :=
  bonus n a = u ∧ bonus n b = v ∧ bonus n x = 0 ∧ bonus n y = 1

private abbrev Pair (j : ℕ) (a b x y : Fin 4) :=
  j < 8 ∧ ({a,b,x,y} : Finset (Fin 4)) = univ ∧
  a ∉ ({b,x,y} : Finset (Fin 4)) ∧ b ∉ ({x,y} : Finset (Fin 4)) ∧ x ≠ y ∧
  role (2*j+1) = a ∧ role (2*j+2) = b ∧
  Shape (2*j) a b x y 1 0 ∧ Shape (2*j+1) a b x y 0 0 ∧ Shape (2*j+2) a b x y 0 1

private theorem compare_pair (law : Rule h w) (c : ℕ → Fin 4 → ℕ)
    (full : ∀ j, j < 9 → (∑ a, c (2*j) a * height h (2*j) a) = w)
    (cap : ∀ n, n < 17 → (∑ a, c n a * height h n a) ≤ w)
    (stay : ∀ n, n < 16 → ∀ a, replace (n+1) a = false → c (n+1) a = c n a)
    (j : ℕ) (a b x y : Fin 4) (pair : Pair j a b x y) :
    c (2*j+2) a = c (2*j) b ∧ c (2*j+2) b = c (2*j) a ∧
    c (2*j+2) x = c (2*j) x ∧ c (2*j+2) y = c (2*j) y ∧ c (2*j) b ≤ c (2*j) a := by
  obtain ⟨hj,perm,ha,hb,hxy,one,two,old,mid,last⟩ := pair
  have load {n u v : ℕ} (e : Shape n a b x y u v) :
      (∑ i, c n i * height h n i) =
      c n a * (h+u) + c n b * (h+v) + c n x * h + c n y * (h+1) := by
    rw [← perm, sum_insert ha, sum_insert hb, sum_insert (by simpa using hxy : x ∉ ({y} : Finset _)),
      sum_singleton]
    simp only [height, e.1, e.2.1, e.2.2.1, e.2.2.2, Nat.add_zero, Nat.add_assoc]
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  have s (i : Fin 4) (ne : i ≠ a) : c (2*j+1) i = c (2*j) i :=
    stay _ (by omega) i (by simp [replace,one,ne])
  have t (i : Fin 4) (ne : i ≠ b) : c (2*j+2) i = c (2*j+1) i :=
    stay (2*j+1) (by omega) i (by simp [replace,two,ne])
  have sx := s x (Ne.symm ha.2.1)
  have sy := s y (Ne.symm ha.2.2)
  have tx := (t x (Ne.symm hb.1)).trans sx
  have ty := (t y (Ne.symm hb.2)).trans sy
  have l := full j (by omega)
  have m := cap (2*j+1) (by omega)
  have r := full (j+1) (by omega)
  rw [load old] at l
  rw [load mid, sx, sy, s b (Ne.symm ha.1), ← t a ha.1] at m
  rw [show 2*(j+1) = 2*j+2 by omega, load last, tx, ty] at r
  have aux := law (c (2*j) x) (c (2*j) y) (c (2*j) b) (c (2*j) a)
    (c (2*j+2) a) (c (2*j+2) b) (by rw [← l]; ring) (by apply le_of_eq_of_le _ m; ring)
      (by rw [← r]; ring)
  exact ⟨aux.1,aux.2.1,tx,ty,aux.2.2⟩

private theorem comparisons (law : Rule h w) (c : ℕ → Fin 4 → ℕ)
    (full : ∀ j, j < 9 → (∑ a, c (2*j) a * height h (2*j) a) = w)
    (cap : ∀ n, n < 17 → (∑ a, c n a * height h n a) ≤ w)
    (stay : ∀ n, n < 16 → ∀ a, replace (n+1) a = false → c (n+1) a = c n a) :
    (∀ a, c 16 a = c 0 a) ∧ c 0 1 ≤ c 0 0 ∧ c 0 1 ≤ c 0 2 ∧
      c 0 3 ≤ c 0 0 ∧ c 0 3 ≤ c 0 2 := by
  have cmp := compare_pair law c full cap stay
  have h₀ := cmp 0 0 1 3 2 (by decide)
  have h₁ := cmp 1 2 3 0 1 (by decide)
  have h₂ := cmp 2 1 2 0 3 (by decide)
  have h₃ := cmp 3 2 1 0 3 (by decide)
  have h₄ := cmp 4 3 2 0 1 (by decide)
  have h₅ := cmp 5 1 0 3 2 (by decide)
  have h₆ := cmp 6 2 1 3 0 (by decide)
  have h₇ := cmp 7 1 2 3 0 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  constructor
  · intro a
    fin_cases a
    · change c 16 0 = c 0 0; omega
    · change c 16 1 = c 0 1; omega
    · change c 16 2 = c 0 2; omega
    · change c 16 3 = c 0 3; omega
  · omega

private theorem initial_load (h : ℕ) (c : ℕ → Fin 4 → ℕ) :
    (∑ a, c 0 a * height h 0 a) =
      h*(c 0 1+c 0 3)+(h+1)*(c 0 0+c 0 2) := by
  rw [Fin.sum_univ_four]
  simp [height,bonus]
  ring

/-- Fullness at the nine even rows forces one request per role at row 16. -/
theorem roles (hh : 3 ≤ h) (c : ℕ → Fin 4 → ℕ)
    (full : ∀ j, j < 9 → (∑ a, c (2*j) a * height h (2*j) a) = 4*h+2)
    (cap : ∀ n, n < 17 → (∑ a, c n a * height h n a) ≤ 4*h+2)
    (stay : ∀ n, n < 16 → ∀ a, replace (n+1) a = false → c (n+1) a = c n a) :
    ∀ a, c 16 a = 1 := by
  have law : Rule h (4*h+2) := fun _ _ _ _ _ _ => Swap.swap_room hh
  obtain ⟨eq,a,b,d,e⟩ := comparisons law c full cap stay
  have load := (initial_load h c).symm.trans (full 0 (by decide))
  obtain ⟨s₁,s₂,t₁,t₂⟩ := Swap.initialization hh load a b d e
  intro i
  rw [eq]
  fin_cases i
  · exact t₁
  · exact s₁
  · exact t₂
  · exact s₂

/-- In a narrower full gap of width at most 22 the initial short count
is at most the initial tall count. A nontrivial gap makes this strict. -/
theorem gap (hw : w ≤ 22) (c : ℕ → Fin 4 → ℕ)
    (full : ∀ j, j < 9 → (∑ a, c (2*j) a * height 5 (2*j) a) = w)
    (cap : ∀ n, n < 17 → (∑ a, c n a * height 5 n a) ≤ w)
    (stay : ∀ n, n < 16 → ∀ a, replace (n+1) a = false → c (n+1) a = c n a) :
    (∀ a, c 16 a = c 0 a) ∧ c 0 1+c 0 3 ≤ c 0 0+c 0 2 ∧
    (w = 0 ∨ w = 22 ∨ c 0 1+c 0 3+1 ≤ c 0 0+c 0 2) := by
  have law : Rule 5 w := fun _ _ _ _ _ _ => Swap.swap_counts hw
  obtain ⟨eq,a,b,d,e⟩ := comparisons law c full cap stay
  have load := (initial_load 5 c).symm.trans (full 0 (by decide))
  exact ⟨eq, Swap.gap_cost hw load a b d e⟩

end DSA.Hardness.SwapTable
