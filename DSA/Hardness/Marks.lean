/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Marking copies of triples

The same copies are marked for all three coordinates. We provide
one copy per triple for a matching and two copies for a double cover.
-/

namespace DSA.Hardness

open Finset

variable {m q k : ℕ}

/-- Mark the first `w i` copies of each triple. Every value is reported by
exactly `k` marked copies in each coordinate. -/
theorem marks (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ)
    (hw : ∀ i, w i ≤ k) (hc : ∀ g x, (∑ i, if v g i = x then w i else 0) = k) :
    ∃ A : Finset (Fin m × Fin k), ∀ g x, (A.filter (fun i => v g i.1 = x)).card = k := by
  refine ⟨univ.filter (fun i => i.2.val < w i.1), ?_⟩
  intro g x
  refine Eq.trans ?_ (hc g x)
  rw [card_eq_sum_ones, sum_filter, sum_filter, Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro i
  by_cases h : v g i = x
  · simp only [h, ite_true]
    rw [← sum_filter, ← card_eq_sum_ones, Fin.card_filter_val_lt, min_eq_right (hw i)]
  · simp [h]

/-- The indicator of a perfect matching gives multiplicities for one copy. -/
theorem of_perfect (v : Fin 3 → Fin m → Fin q) (A : Finset (Fin m))
    (hi : ∀ g, Set.InjOn (v g) ↑A) (ha : A.card = q) :
    ∃ w : Fin m → ℕ, (∀ i, w i ≤ 1) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 1) := by
  refine ⟨fun i => if i ∈ A then 1 else 0, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ A <;> simp [h]
  intro g x
  have full : A.image (v g) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn (hi g), ha, Fintype.card_fin]
  obtain ⟨i, hiA, rfl⟩ := mem_image.mp (show x ∈ A.image (v g) by rw [full]; exact mem_univ x)
  rw [Fintype.sum_eq_single i]
  · simp [hiA]
  · intro j hji
    by_cases hj : j ∈ A
    · have hne : v g j ≠ v g i := fun h => hji (hi g hj hiA h)
      simp [hne]
    · simp [hj]

end DSA.Hardness
