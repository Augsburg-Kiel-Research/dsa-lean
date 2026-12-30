/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridWallMismatch

@[expose] public section

/-!
## Isolation in the original packing

At the central slot the parents have height two and the walls have
height one in the rounded units. Lifting the order back to the actual
addresses gives a space of length strictly less than three units between
the two walls. No second parent can enter that space.
-/

namespace DSA.Hardness.Grid.WallGeometry
open Finset
variable {u a D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {ha : 0 < a}
  {P : Middle u a S} {y : Job u I → ℕ}
local notation "T" => (tape hu ha P)
local notation "H" => (4*(2*u^2) + D/a)
local notation "w" => (fun c : Cell u => y (wall c) / a)
local notation "p" => (fun b : Block u => y (test (Subtype.val (P.parent b))) / a)


private theorem parent_live (i : Block u) : (T).Active (test (P.parent i).val) (2*u) :=
  (parent_active hu ha P i _ le_rfl).mpr i.1.isLt

private theorem wall_live (c : Cell u) : (T).Active (wall c) (2*u) :=
  wall_test hu ha P c 0 (Nat.zero_le _)

private theorem parent_size (i : Block u) : (T).height (test (P.parent i).val) = 2*a :=
  P.size i

variable (hp : (tape hu ha P).Packed y (4*(2*u^2)*a+D))
include hp

private theorem original_sep (i : Block u) (c : Cell u) :
    y (wall c)+a ≤ y (test (P.parent i).val) ∨
      y (test (P.parent i).val)+2*a ≤ y (wall c) := by
  have sep := hp.apart (wall_live c) (parent_live i) (by simp [wall,test])
  rw [parent_size] at sep
  exact sep

private theorem parent_sep (i j : Block u) (ne : i ≠ j) :
    Spacing.Separate (p i) 2 (p j) 2 := by
  have h : (test (P.parent i).val : Job u I) ≠ test (P.parent j).val := by
    intro e
    simp only [test,Sum.inr.injEq,Sum.inl.injEq] at e
    exact ne (P.parent.injective (Subtype.ext e))
  have sep := scale_apart ha hp (parent_live i) (parent_live j) h
  rwa [parent_size,parent_size,Nat.mul_div_cancel _ ha] at sep

private theorem parent_top (i : Block u) : p i+2 ≤ H := by
  have ht := scale_top ha hp (test (P.parent i).val)
  rwa [parent_size,Nat.mul_div_cancel _ ha] at ht

private theorem clear (i : Block u) (c : Cell u) : w c < p i ∨ p i+2 ≤ w c := by
  rcases original_sep hp i c with h|h
  · have := scale_order ha h
    rw [Nat.div_self ha] at this
    exact .inl this
  · have := scale_order ha h
    rw [Nat.mul_div_cancel _ ha] at this
    exact .inr this

private theorem lift (i : Block u) (pos : 0 < p i)
    (left : p i-1 ∈ univ.image w) (right : p i+2 ∈ univ.image w) :
    ∃ l r : Cell u, y (wall l)+a ≤ y (test (P.parent i).val) ∧
      y (test (P.parent i).val)+2*a ≤ y (wall r) ∧ y (wall r) < y (wall l)+4*a := by
  obtain ⟨l,_,hl⟩ := mem_image.mp left
  obtain ⟨r,_,hr⟩ := mem_image.mp right
  dsimp only at pos hl hr
  refine ⟨l,r,?_,?_,?_⟩
  · rcases original_sep hp i l with h|h
    · exact h
    have := scale_order ha h
    rw [Nat.mul_div_cancel _ ha] at this
    omega
  · rcases original_sep hp i r with h|h
    · have := scale_order ha h
      rw [Nat.div_self ha] at this
      omega
    exact h
  · have h : y (wall r)/a < y (wall l)/a + 4 := by omega
    have ht := (Nat.div_lt_iff_lt_mul ha).mp h
    rw [add_mul] at ht
    exact ht.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

variable [Fintype I]

omit hp in
private theorem central (t : ℕ) (ht : t < H) (hv : t ∉ holes T y a H (2*u)) :
    t ∈ univ.image w ∨ ∃ i, p i ≤ t ∧ t < p i + 2 := by
  have occupied : t ∈ busy T y a (2*u) := by
    by_contra miss
    exact hv (mem_sdiff.mpr ⟨mem_range.mpr ht,miss⟩)
  obtain ⟨j,hj,hlo,hhi⟩ := mem_busy.mp occupied
  rcases (active_test_slot hu ha P 0 (Nat.zero_le _) j).mp hj with ⟨c,rfl⟩ | ⟨k,rfl,hk⟩
  · change t < y (wall c)/a + a/a at hhi
    rw [Nat.div_self ha] at hhi
    exact .inl (mem_image.mpr ⟨c,mem_univ _,Nat.le_antisymm hlo (Nat.le_of_lt_succ hhi)⟩)
  · obtain ⟨i,rfl⟩ := as_parent P k (Nat.eq_zero_of_le_zero hk.1)
    rw [parent_size,Nat.mul_div_cancel _ ha] at hhi
    exact .inr ⟨i,hlo,hhi⟩

theorem neighbors :
    ∃ R : Finset (Block u), 2*u^2 - R.card ≤ (48*u+5)*(D/a)+50 ∧
      ∀ i ∈ R, ∃ l r : Cell u, y (wall l)+a ≤ y (test (P.parent i).val) ∧
        y (test (P.parent i).val)+2*a ≤ y (wall r) ∧ y (wall r) < y (wall l)+4*a := by
  obtain ⟨s,hw,hR⟩ := survey hp
  have hc : ∀ i c, s.w c < p i ∨ p i+2 ≤ s.w c := by rw [hw]; exact clear hp
  obtain ⟨R,size,ok⟩ := s.rounded (block_card u) hR (D := D/a) rfl p _
    (row_holes hp (t := 2*u) le_rfl).le (parent_top hp) (parent_sep hp) hc
    (by rw [hw]; exact central)
  rw [hw] at ok
  refine ⟨R,size.trans_eq (by ring),fun i hi => ?_⟩
  obtain ⟨pos,l,r⟩ := ok i hi
  exact lift hp i pos l r

end DSA.Hardness.Grid.WallGeometry

namespace DSA.Hardness.Grid
open Finset
variable {u a D : ℕ} {I : Type} [Fintype I] {S : Prefix I} {hu : 0 < u} {ha : 0 < a}
  {P : Middle u a S} {y : Job u I → ℕ}

/-- Only initially defective positions need marks, and at most three
parents can be charged to each. -/
theorem isolated_sharp (hp : (tape hu ha P).Packed y (4*(2*u^2)*a+D)) :
    ∃ R : Finset (Block u), 2*u^2 - R.card ≤ (48*u+5)*(D/a)+50 ∧
      ∀ i ∈ R, ∃ l r : Cell u, y (wall l)+a ≤ y (test (P.parent i).val) ∧
        y (test (P.parent i).val)+2*a ≤ y (wall r) ∧ y (wall r) < y (wall l)+4*a :=
  WallGeometry.neighbors hp

theorem isolated (hp : (tape hu ha P).Packed y (4*(2*u^2)*a+D)) :
    ∃ R : Finset (Block u), 2*u^2 - R.card ≤ (64*u+10)*(D/a)+82 ∧
      ∀ i ∈ R, ∃ l r : Cell u, y (wall l)+a ≤ y (test (P.parent i).val) ∧
        y (test (P.parent i).val)+2*a ≤ y (wall r) ∧ y (wall r) < y (wall l)+4*a := by
  obtain ⟨R,size,ok⟩ := isolated_sharp hp
  exact ⟨R,size.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by decide)),ok⟩

end DSA.Hardness.Grid
