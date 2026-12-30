/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Distinguished
public import DSA.Hardness.Marks
public import DSA.Hardness.Route

@[expose] public section

/-!
# Routing every copy through the three coordinate lists

A single choice of marked copies works in all three coordinate phases.
In particular the class never changes when the coordinate rank changes.
The lists used for these tests are computed from the coordinates alone.
-/

namespace DSA.Hardness
open Finset

variable {m q k : ℕ} (v : Fin 3 → Fin m → Fin q)

theorem covered_surjective {w : Fin m → ℕ} (hk : 0 < k)
    (hc : ∀ g x, (∑ i, if v g i = x then w i else 0) = k) (g : Fin 3) :
    Function.Surjective (v g) := by
  intro x
  by_contra hn
  have he := hc g x
  rw [sum_eq_zero (fun i _ => ite_eq_right (fun h => hn ⟨i,h⟩))] at he
  omega

/-- The properties of W required by both directions of the test. -/
structure Lists (W : Fin 3 → Fin m → Fin q) : Prop where
  start : ∀ g i, i.val < q → (W g i).val = i.val
  counts : ∀ g x, (univ.filter (fun i => W g i = x)).card =
    (univ.filter (fun i => v g i = x)).card
  sorted : ∀ g i j, q ≤ i.val → i ≤ j → W g i ≤ W g j

theorem make_lists (h : ∀ g, Function.Surjective (v g)) :
    ∃ W, Lists v W := by
  choose W hW using fun g => distinguished (v g) (h g)
  exact ⟨W, fun g => (hW g).1, fun g => (hW g).2.1, fun g => (hW g).2.2⟩

/-- Routing plan for k copies. Both coordinate roles use the same
destination. The common marked set describes the class of each copy. -/
structure Plan (W : Fin 3 → Fin m → Fin q) (k : ℕ) where
  marked : Finset (Fin m × Fin k)
  dest : Fin 3 → Equiv.Perm (Fin m × Fin k)
  reports : ∀ g i, W g (dest g i).1 = v g i.1
  selected : ∀ g i, (dest g i).1.val < q ↔ i ∈ marked

variable {W : Fin 3 → Fin m → Fin q}

theorem Plan.sameClass (a : Plan v W k) (g g' : Fin 3) (i : Fin m × Fin k) :
    (a.dest g i).1.val < q ↔ (a.dest g' i).1.val < q :=
  (a.selected g i).trans (a.selected g' i).symm

theorem plan_of_cover (hq : q ≤ m) (hW : Lists v W)
    (w : Fin m → ℕ) (hw : ∀ i, w i ≤ k)
    (hc : ∀ g x, (∑ i, if v g i = x then w i else 0) = k) :
    Nonempty (Plan v W k) := by
  obtain ⟨A,hA⟩ := marks v w hw hc
  choose f hf using fun g => route (v g) (W g) hq (hW.start g) (hW.counts g) A (hA g)
  exact ⟨A,f,fun g i => (hf g i).1,fun g i => (hf g i).2⟩

theorem plan_of_matching (hq : q ≤ m) (hW : Lists v W) (A : Finset (Fin m))
    (hi : ∀ g, Set.InjOn (v g) ↑A) (ha : A.card = q) :
    Nonempty (Plan v W 1) := by
  obtain ⟨w,hw,hc⟩ := of_perfect v A hi ha
  exact plan_of_cover v hq hW w hw hc

end DSA.Hardness
