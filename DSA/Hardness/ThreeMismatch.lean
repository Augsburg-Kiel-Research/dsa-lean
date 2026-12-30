/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeMismatchCount
public import DSA.Hardness.ThreeArrayLoad

@[expose] public section

/-!
# Matched walls and remaining positions in the array

The initial and final block families are separately disjoint. The long
final blocks cover all but 32+D positions. Except on at most 4uD+32
walls, every wall cell belongs to the correct row and column.
-/

namespace DSA.Hardness.Three.Array
open Finset

variable {u D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {y : Job u I → ℕ}

theorem final_uncovered_eq (hp : (tape u hu S).Packed y (64*u^2+D)) :
    (range (64*u^2+D) \ longCells y).card = D+32 := by
  let cells (b : Long u) := Ico (y (final b)) (y (final b)+32)
  have sub : longCells y ⊆ range (64*u^2+D) := by
    intro x hx
    obtain ⟨b,_,h⟩ := mem_biUnion.mp hx
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (hp.top_nat (final b)))
  have disjoint : (↑(univ : Finset (Long u)) : Set (Long u)).PairwiseDisjoint cells := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro x ha hb
    have := mem_Ico.mp ha
    have := mem_Ico.mp hb
    have sep := long_apart hp ne
    unfold Spacing.Separate at sep
    omega
  rw [card_sdiff_of_subset sub,card_range,longCells,card_biUnion disjoint]
  simp only [cells,Nat.card_Ico,Nat.add_sub_cancel_left,sum_const,card_univ,
    long_card hu,smul_eq_mul]
  have : 0 < u^2 := by positivity
  omega

theorem final_uncovered (hp : (tape u hu S).Packed y (64*u^2+D)) :
    (range (64*u^2+D) \ longCells y).card ≤ D+32 :=
  (final_uncovered_eq hp).le

variable [Fintype I]

theorem mismatch (hp : (tape u hu S).Packed y (64*u^2+D)) :
    ∃ A : Finset (Cell u), (univ \ A).card ≤ 4*u*D+32 ∧
      ∀ c ∈ A, ∀ x ∈ Ico (y (wall c)) (y (wall c)+5),
        (∃ b : Block u, b.1 = c.1 ∧ x ∈ Ico (y (initial b)) (y (initial b)+32)) ∧
          ∃ b : Long u, b.val.1 = c.2 ∧ x ∈ Ico (y (final b)) (y (final b)+32) := by
  apply mismatch_of_full hp (fun r => rows_full S hu r.val r.isLt.le)
  intro r
  rw [Nat.add_assoc]
  exact columns_full S hu (r.val+1) r.isLt

end DSA.Hardness.Three.Array
