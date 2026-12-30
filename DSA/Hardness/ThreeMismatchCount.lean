/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeMismatchSlots

@[expose] public section

/-!
# Charging discarded walls to free cells

Charge a failed wall to a position vacant immediately before its row
arrives, vacant just after its column departs, or occupied by a short
end piece. Since all walls coexist, no two charges use the same cell.
-/

namespace DSA.Hardness.Three.Array
open Finset

variable {u D H : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {y : Job u I → ℕ}

/-- The bound on exceptional positions also bounds the number of walls
touching them, since walls occupy disjoint cells. -/
theorem avoiding (hp : (tape u hu S).Packed y H) (B : Finset ℕ) :
    ∃ A : Finset (Cell u), (univ \ A).card ≤ B.card ∧
      ∀ c ∈ A, ∀ x ∈ Ico (y (wall c)) (y (wall c)+5), x ∉ B := by
  let A := univ.filter (fun c : Cell u => Disjoint (Ico (y (wall c)) (y (wall c)+5)) B)
  refine ⟨A,?_,fun c h _ hx => disjoint_left.mp (mem_filter.mp h).2 hx⟩
  have witness (c : ↥(univ \ A)) :
      ∃ x ∈ B, x ∈ Ico (y (wall c.val)) (y (wall c.val)+5) := by
    by_contra! h
    exact (mem_sdiff.mp c.property).2
      (mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr fun x hx hb => h x hb hx⟩)
  choose x hx atWall using witness
  let f (c : ↥(univ \ A)) : ↥B := ⟨x c,hx c⟩
  have inj : Function.Injective f := by
    intro c d e
    have eq : x c = x d := congrArg Subtype.val e
    apply Subtype.ext
    by_contra ne
    have := mem_Ico.mp (atWall c)
    have := mem_Ico.mp (atWall d)
    have sep := wall_apart hp ne
    unfold Spacing.Separate at sep
    omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

variable [Fintype I]

/-- At most D cells per full snapshot are vacant. -/
private theorem vacant_bound (hp : (tape u hu S).Packed y (64*u^2+D))
    (times : Row u → ℕ)
    (full : ∀ r, (tape u hu S).input.load (times r) = ((32*(2*u^2) : ℕ) : ℚ)) :
    (univ.biUnion (fun r => range (64*u^2+D) \ (tape u hu S).occupied y (times r))).card
      ≤ 2*u*D := by
  refine card_biUnion_le.trans_eq ?_
  have eq (r : Row u) :
      (range (64*u^2+D) \ (tape u hu S).occupied y (times r)).card = D := by
    rw [card_sdiff_of_subset (hp.occupied_subset _),card_range,hp.occupied_card (full r)]
    omega
  rw [sum_const_nat (m := D) (fun r _ => eq r),card_univ,Fintype.card_fin]

theorem mismatch_of_full (hp : (tape u hu S).Packed y (64*u^2+D))
    (rows : ∀ r : Row u, (tape u hu S).input.load r.val = ((32*(2*u^2) : ℕ) : ℚ))
    (cols : ∀ r : Row u, (tape u hu S).input.load (afterTests u S + r.val + 1 : ℕ) =
      ((32*(2*u^2) : ℕ) : ℚ)) :
    ∃ A : Finset (Cell u), (univ \ A).card ≤ 4*u*D+32 ∧
      ∀ c ∈ A, ∀ x ∈ Ico (y (wall c)) (y (wall c)+5),
        (∃ b : Block u, b.1 = c.1 ∧ x ∈ Ico (y (initial b)) (y (initial b)+32)) ∧
          ∃ b : Long u, b.val.1 = c.2 ∧ x ∈ Ico (y (final b)) (y (final b)+32) := by
  let holes (t : ℕ) := range (64*u^2+D) \ (tape u hu S).occupied y t
  let R := univ.biUnion (fun r : Row u => holes r.val)
  let C := univ.biUnion (fun r : Row u => holes (afterTests u S + r.val + 1))
  have hr : R.card ≤ 2*u*D := vacant_bound hp (fun r => r.val) rows
  have hc : C.card ≤ 2*u*D := vacant_bound hp (fun r => afterTests u S + r.val + 1) cols
  obtain ⟨A,size,good⟩ := avoiding hp (R ∪ C ∪ edgeCells y)
  refine ⟨A,size.trans ?_,?_⟩
  · have := edgeCells_card y
    have := card_union_le (R ∪ C) (edgeCells y)
    have := card_union_le R C
    rw [Nat.mul_assoc] at hr hc
    rw [Nat.mul_assoc 4]
    omega
  · intro c ha x hx
    have top : y (wall c)+5 ≤ 64*u^2+D := hp.top_nat (wall c)
    have inside : x ∈ range (64*u^2+D) :=
      mem_range.mpr ((mem_Ico.mp hx).2.trans_le top)
    have ok := good c ha x hx
    simp only [mem_union,not_or] at ok
    constructor
    · apply row_cover hp hx
      by_contra free
      exact ok.1.1 (mem_biUnion.mpr ⟨c.1,mem_univ _,mem_sdiff.mpr ⟨inside,free⟩⟩)
    · apply column_cover hp hx _ ok.2
      by_contra free
      exact ok.1.2 (mem_biUnion.mpr ⟨c.2,mem_univ _,mem_sdiff.mpr ⟨inside,free⟩⟩)

end DSA.Hardness.Three.Array
