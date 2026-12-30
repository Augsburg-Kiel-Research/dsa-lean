/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Spacing

@[expose] public section

/-!
## Isolated parents on the rounded line

If a pair of parents touches, its four positions must contain a mark.
At most three disjoint parents can be charged to that same mark, since
their starts lie in a window of six positions. Vacant positions and
strip ends are charged separately.
-/

namespace DSA.Hardness.Grid.WallGeometry
open Finset
variable {B : Type} [Fintype B] {H : ℕ}

theorem count (p : B → ℕ) (W M V : Finset ℕ)
    (top : ∀ i, p i+2 ≤ H)
    (sep : ∀ i j, i ≠ j → Spacing.Separate (p i) 2 (p j) 2)
    (cover : ∀ x < H, x ∉ V → x ∈ W ∨ ∃ i, p i ≤ x ∧ x < p i+2)
    (mark : ∀ i j, p i+2 = p j → ∃ x ∈ M, p i ≤ x ∧ x < p i+4) :
    ∃ R : Finset B, Fintype.card B - R.card ≤ 3*M.card + 2*V.card + 2 ∧
      ∀ i ∈ R, 0 < p i ∧ p i-1 ∈ W ∧ p i+2 ∈ W := by
  classical
  have inj : Function.Injective p := by
    intro i j e
    by_contra ne
    rcases sep i j ne with h | h <;> omega
  let near (x : ℕ) := univ.filter (fun i => p i ≤ x+2 ∧ x < p i+4)
  have size (x) : (near x).card ≤ 3 := by
    suffices (near x).card ≤ (range 3).card by simpa
    apply card_le_card_of_injOn (fun i => (x+2 - p i)/2)
    · intro i hi
      have := (mem_filter.mp hi).2
      apply mem_range.mpr
      change (x+2-p i)/2 < 3
      omega
    · intro i hi j hj e
      change (x+2-p i)/2 = (x+2-p j)/2 at e
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      by_contra ne
      rcases sep i j ne with h | h <;> omega
  have many : (M.biUnion near).card ≤ 3*M.card := by
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => size x)).trans_eq ?_)
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
  let starts := (V.image (fun x => x+1) ∪ V.image (fun x => x-2)) ∪ {0,H-2}
  let bd := univ.filter (fun i => p i ∈ starts)
  have bound : bd.card ≤ 2*V.card+2 := by
    refine (card_le_card_of_injOn p (fun _ hi => (mem_filter.mp hi).2) inj.injOn).trans ?_
    unfold starts
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_le_two).trans_eq ?_)
    rw [two_mul]
  let lost := M.biUnion near ∪ bd
  refine ⟨univ \ lost,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := (card_union_le _ _).trans (Nat.add_le_add many bound)
    unfold lost
    omega
  intro i hi
  obtain ⟨nmark,nbd⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hi).2)
  have outside : p i ∉ starts := fun h => nbd (mem_filter.mpr ⟨mem_univ _,h⟩)
  simp only [starts,mem_union,mem_insert,mem_singleton,not_or] at outside
  have ht := top i
  have pos : 0 < p i := by omega
  have free : p i - 1 ∉ V ∧ p i + 2 ∉ V := by
    constructor
    · intro h
      exact outside.1.1 (mem_image.mpr ⟨_,h,by omega⟩)
    · intro h
      exact outside.1.2 (mem_image.mpr ⟨_,h,by omega⟩)
  have absent (x) (hx : x ∈ M) (h : p i ≤ x+2 ∧ x < p i+4) : False :=
    nmark (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  refine ⟨pos,?_,?_⟩
  · rcases cover _ (by omega : p i-1 < H) free.1 with h | ⟨j,hj,hj'⟩
    · exact h
    have ne : i ≠ j := by rintro rfl; omega
    have e : p j+2 = p i := by rcases sep i j ne with h|h <;> omega
    obtain ⟨x,hx,h⟩ := mark j i e
    exact (absent x hx (by omega)).elim
  · rcases cover _ (by omega : p i+2 < H) free.2 with h | ⟨j,hj,hj'⟩
    · exact h
    have ne : i ≠ j := by rintro rfl; omega
    have e : p i+2 = p j := by rcases sep i j ne with h|h <;> omega
    obtain ⟨x,hx,h⟩ := mark i j e
    exact (absent x hx (by omega)).elim

end DSA.Hardness.Grid.WallGeometry
