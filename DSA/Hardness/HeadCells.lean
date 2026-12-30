/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Merge
public import DSA.Hardness.Division
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The cells of one head iteration

After the merge, all seven arrivals must use its gap. The total volume
of the live arrivals equals the volume of the parent at all five
snapshots, so the gap has less than one scaled unit of slack throughout.
-/

namespace DSA.Hardness.Merge
open Finset Spacing
open Spacing.Division (Kind live size)
open Spacing.Division.Kind

variable {J : Type*} {K D a l u x y : ℕ} {A : Kind → ℕ}

private def singletons (A : Kind → ℕ) : Division.Positions := fun k => {A k}

private theorem single_fits (ha : 0 < a)
    (bounds : ∀ k, l ≤ A k ∧ A k + size k * a ≤ u)
    (apart : ∀ j, ∀ k ∈ live j, ∀ k' ∈ live j, k ≠ k' →
      Separate (A k) (size k * a) (A k') (size k' * a)) :
    Division.Fits (singletons A) a l u := by
  refine ⟨ha, card_singleton _, ?_, ?_⟩
  · intro k b hb t ht
    obtain rfl := mem_singleton.mp hb
    have := bounds k
    have := mem_Ico.mp ht
    exact mem_Ico.mpr (by omega)
  · intro j k hk k' hk' b hb b' hb' ne
    obtain rfl := mem_singleton.mp hb
    obtain rfl := mem_singleton.mp hb'
    have hne : k ≠ k' := by
      intro he
      subst k'
      exact ne.elim (fun h => h rfl) (fun h => h rfl)
    apply disjoint_left.mpr
    intro t ht ht'
    have := mem_Ico.mp ht
    have := mem_Ico.mp ht'
    rcases apart j k hk k' hk' hne with h | h <;> omega

private theorem single_small (h : Division.Fits (singletons A) a l u)
    (slack : u-l-21*a < a) : Division.Small (singletons A) a l u := by
  intro j
  have load : (∑ k ∈ live j, size k * ((singletons A) k).card) = 21 := by
    fin_cases j <;> simp [singletons, live, size]
  rw [card_sdiff_of_subset (h.inside j), Nat.card_Ico, h.occupied j, load]
  exact slack

private theorem single_order (h : Division.Fits (singletons A) a l u)
    (slack : u-l-21*a < a) :
    (A first + 7*a ≤ A last ∧ A last + 7*a ≤ A second) ∨
    (A second + 7*a ≤ A last ∧ A last + 7*a ≤ A first) := by
  obtain ⟨_,_,_,r,_,s,_,b,_,_,_,hr,_,hs,_,hb,ho⟩ :=
    Division.ordered h (single_small h slack)
  simp only [singletons, singleton_inj] at hr hs hb
  rw [hr, hs, hb]
  rcases ho with h | h
  · exact Or.inl h.2.2.2.2.2
  · exact Or.inr h.2.2.2.2.2

/-- After removing the old head and waiting job, no continuing request
lies in the interval occupied by the three children. The interval contains
both old jobs and the last child lies between the first two, regardless
of the orientation of the departing pair. -/
theorem head_cells (s : Fixed J K D (7*a)) (A : Kind → ℕ)
    (ha : 0 < a) (small : D < a)
    (head : s.Fits x (7*a)) (wait : s.Fits y (2*(7*a)))
    (separate : Separate x (7*a) y (2*(7*a)))
    (fit : ∀ k, s.Fits (A k) (size k * a))
    (apart : ∀ j, ∀ k ∈ live j, ∀ k' ∈ live j, k ≠ k' →
      Separate (A k) (size k * a) (A k') (size k' * a)) :
    ∃ l u, (∀ i ∈ s.jobs, s.pos i < l ∨ u ≤ s.pos i) ∧
      (l ≤ x ∧ x < u) ∧ (l ≤ y ∧ y < u) ∧
      (l ≤ A first ∧ A first < u) ∧ (l ≤ A second ∧ A second < u) ∧
      (l ≤ A last ∧ A last < u) ∧
      ((A first + 7*a ≤ A last ∧ A last + 7*a ≤ A second) ∨
        (A second + 7*a ≤ A last ∧ A last + 7*a ≤ A first)) := by
  have parent_fit : s.Fits (A parent) (3*(7*a)) := by
    rw [← Nat.mul_assoc]
    exact fit parent
  obtain ⟨l,u,g,slack,inside⟩ :=
    head_merge s (by omega) head wait separate parent_fit
  have bounds (k : Kind) : l ≤ A k ∧ A k + size k * a ≤ u := by
    have hmin : 3 ≤ size k := by cases k <;> decide
    have := Nat.mul_le_mul_right a hmin
    exact inside _ _ (by omega) (fit k)
  have old := g.head
  have due := g.waiting
  have bottom (k : Kind) : l ≤ A k ∧ A k < u := by
    have hp : 0 < size k * a := Nat.mul_pos (by cases k <;> decide) ha
    have := bounds k
    omega
  refine ⟨l,u,?_,by omega,by omega,bottom first,bottom second,bottom last,
    single_order (single_fits ha bounds apart) (by omega)⟩
  intro i hi
  have := s.positive i hi
  rcases g.gap.sides (by omega) i hi with h | h <;> omega

end DSA.Hardness.Merge
