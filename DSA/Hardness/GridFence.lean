/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridBand
public import DSA.Hardness.GridWall
public import DSA.Hardness.GridTimePeak

@[expose] public section

/-!
# Chambers cut out by isolated parents

The two neighboring walls leave space for one parent and less than
one further wall. All requests in the middle must respect both cuts.
-/

namespace DSA.Hardness.Grid
open Finset Spacing
variable {u a H D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {ha : 0 < a}
  {P : Middle u a S} {y : Job u I → ℕ}

def wallCells (y : Job u I → ℕ) (a : ℕ) :=
  univ.biUnion fun c : Cell u => Ico (y (wall c)) (y (wall c)+a)

variable (hp : (tape hu ha P).Packed y H)
include hp

theorem wall_card : (wallCells y a).card = 2*(2*u^2)*a := by
  have ds : (↑(univ : Finset (Cell u)) : Set (Cell u)).PairwiseDisjoint
      (fun c => Ico (y (wall c)) (y (wall c)+a)) := by
    intro c _ d _ ne
    refine disjoint_left.mpr ?_
    intro z hz h'
    have := mem_Ico.mp hz
    have := mem_Ico.mp h'
    rcases walls_apart hp c d ne with e | e <;> omega
  rw [wallCells,card_biUnion ds,sum_const_nat (m := a) (fun _ _ => by simp [Nat.card_Ico]),
    card_univ,cell_card]

theorem parent_apart (i j : Block u) (ne : i ≠ j) :
    Separate (y (test (P.parent i).val)) (2*a) (y (test (P.parent j).val)) (2*a) := by
  have h : (test (P.parent i).val : Job u I) ≠ test (P.parent j).val := by
    intro e
    simp only [test,Sum.inr.injEq,Sum.inl.injEq] at e
    exact ne (P.parent.injective (Subtype.ext e))
  have alive (b : Block u) : (tape hu ha P).Active (test (P.parent b).val) (2*u) :=
    (parent_active hu ha P b _ le_rfl).mpr b.1.isLt
  have v := hp.apart (alive i) (alive j) h
  change y _ + S.height _ ≤ _ ∨ y _ + S.height _ ≤ _ at v
  rwa [P.size i,P.size j] at v

theorem chamber_data (R : Finset (Block u)) (l r : ↥R → Cell u)
    (bounds : ∀ i : ↥R, y (wall (l i))+a ≤ y (test (P.parent i.val).val) ∧
        y (test (P.parent i.val).val)+2*a ≤ y (wall (r i)) ∧
        y (wall (r i)) < y (wall (l i))+4*a) :
    ∃ B : Band ↥R H, B.Safe S (y ∘ test) ∧ B.walls.card = 2*(2*u^2)*a ∧
      (∀ i, (B.c i).span < 2*(2*a)) ∧
      ∀ i, y (test (P.parent i.val).val) ∈ Ico (B.c i).lo (B.c i).hi := by
  let c (i : ↥R) : Chamber := ⟨y (wall (l i))+a,y (wall (r i))⟩
  let x (i : ↥R) := y (test (P.parent i.val).val)
  have size (i : ↥R) : (c i).lo ≤ x i ∧ x i+2*a ≤ (c i).hi ∧
      (c i).hi < (c i).lo+3*a := by
    have := bounds i
    unfold c x
    dsimp
    omega
  have top (b : Cell u) : y (wall b)+a ≤ H := hp.top_nat (wall b)
  have cut (i : ↥R) (j : I) : (c i).cut (y (test j)) (S.height j) := by
    have := avoid_wall hp j (l i)
    have := avoid_wall hp j (r i)
    unfold Separate at *
    simp only [Chamber.cut,c]
    omega
  have before (i j : ↥R) (h : x i+2*a ≤ x j) : (c i).hi ≤ (c j).lo := by
    have t : x j+2*a ≤ (c i).hi ∨ (c i).hi+a ≤ x j := by
      have t := avoid_wall hp (P.parent j.val).val (r i)
      rw [P.size] at t
      exact t
    have := size i
    have := size j
    omega
  have sep (i j : ↥R) (ne : i ≠ j) : (c i).hi ≤ (c j).lo ∨ (c j).hi ≤ (c i).lo :=
    (parent_apart hp i.val j.val (fun he => ne (Subtype.ext he))).imp (before i j) (before j i)
  have clear (i : ↥R) (z : ℕ) (hz : z ∈ Ico (c i).lo (c i).hi) : z ∉ wallCells y a := by
    intro m
    obtain ⟨b,_,h⟩ := mem_biUnion.mp m
    have v := mem_Ico.mp h
    have v' := mem_Ico.mp hz
    simp only [c] at v'
    have hb : b ≠ l i := by rintro rfl; omega
    have hb' : b ≠ r i := by rintro rfl; omega
    have e := walls_apart hp b _ hb
    have e' := walls_apart hp b _ hb'
    have p := avoid_wall hp (P.parent i.val).val b
    rw [P.size] at p
    have hi := bounds i
    unfold Separate at *
    omega
  have high (i : ↥R) : (c i).hi ≤ H := (Nat.le_add_right _ _).trans (top (r i))
  have sub : wallCells y a ⊆ range H := by
    intro z hz
    obtain ⟨b,_,h⟩ := mem_biUnion.mp hz
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (top b))
  let B : Band ↥R H := ⟨c,high,sep,wallCells y a,sub,clear⟩
  refine ⟨B,⟨cut,?_⟩,wall_card hp,?_,?_⟩
  · intro j z hz m
    obtain ⟨b,_,h⟩ := mem_biUnion.mp m
    have := mem_Ico.mp h
    have h' := mem_Ico.mp hz
    simp only [Function.comp_apply] at h'
    rcases avoid_wall hp j b with e | e <;> omega
  · intro i
    change (c i).span < _
    unfold Chamber.span
    have := size i
    omega
  · intro i
    exact mem_Ico.mpr ⟨(size i).1, (Nat.lt_add_of_pos_right (by omega : 0 < 2*a)).trans_le
      (size i).2.1⟩

end DSA.Hardness.Grid
