/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridWallGeometry
public import DSA.Hardness.GridWallSlots

@[expose] public section

/-!
## The retained walls of the square array

A vacancy at the slot immediately preceding one row event or
following one column event costs at most one wall. Remove these
positions and the four positions of the short blocks.
-/

namespace DSA.Hardness.Grid.WallGeometry
open Finset
variable {u a D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {ha : 0 < a}
  {P : Middle u a S} {y : Job u I → ℕ}
local notation "T" => (tape hu ha P)
local notation "H" => (4*(2*u^2) + D/a)
local notation "w" => (fun c : Cell u => y (wall c) / a)
local notation "x" => (fun i : Block u => y (initial i) / a)
local notation "z" => (fun j : Long u => y (final j) / a)


variable (hp : (tape hu ha P).Packed y (4*(2*u^2)*a+D))
include hp

private theorem first_sep (i j : Block u) (ne : i ≠ j) :
    Spacing.Separate (x i) 4 (x j) 4 := by
  have act (b : Block u) := (initial_active hu ha P b 0).mpr (Nat.zero_le _)
  have sep := scale_apart ha hp (act i) (act j) (fun e => ne (Sum.inl.inj e))
  change Spacing.Separate (x i) (4*a/a) (x j) (4*a/a) at sep
  rwa [Nat.mul_div_cancel _ ha] at sep

private theorem last_sep (i j : Long u) (ne : i ≠ j) :
    Spacing.Separate (z i) 4 (z j) 4 := by
  have act (b : Long u) := (final_active hu ha P b (afterTests u S + 2*u)).mpr
    ⟨Nat.add_lt_add_left b.val.1.isLt _,le_rfl⟩
  have sep := scale_apart ha hp (act i) (act j) (by simpa [final] using ne)
  change Spacing.Separate (z i) (4*a/a) (z j) (4*a/a) at sep
  rwa [Nat.mul_div_cancel _ ha] at sep

variable [Fintype I]

omit hp in
private theorem vacant_bound (times : Row u → ℕ)
    (full : ∀ r, (holes T y a H (times r)).card = D/a) :
    (univ.biUnion (fun r => holes T y a H (times r))).card ≤ 2*u*(D/a) := by
  refine card_biUnion_le.trans_eq ?_
  rw [sum_const_nat (m := D/a) (fun r _ => full r),card_univ,Fintype.card_fin]

theorem survey : ∃ s : Survey (Block u) (Cell u) (Long u) H,
    s.w = w ∧ 2*(2*u^2) - s.R.card ≤ 4*u*(D/a)+4 := by
  let L := univ.biUnion (fun r : Row u => holes T y a H r.val)
  let F := univ.biUnion (fun r : Row u => holes T y a H (afterTests u S+(r.val+1)))
  let B := L ∪ F ∪ tips y a
  let R := univ.filter (fun c : Cell u => w c ∉ B)
  have size : 2*(2*u^2) - R.card ≤ 4*u*(D/a)+4 := by
    have le : (univ \ R).card ≤ B.card := by
      apply card_le_card_of_injOn w _ (walls_inj hp).injOn
      intro c hc
      by_contra miss
      exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _,miss⟩)
    rw [card_sdiff_of_subset (subset_univ _), card_univ,cell_card] at le
    have hl : L.card ≤ 2*u*(D/a) := vacant_bound _ fun r => row_holes hp r.isLt.le
    have hf : F.card ≤ 2*u*(D/a) := vacant_bound _ fun r => col_holes hp r.isLt
    refine le.trans ((card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hl hf)) tips_card).trans_eq ?_))
    ring
  have fit (c : Cell u) : w c ∈ range H := by
    have top := scale_top ha hp (wall c)
    change w c + a/a ≤ H at top
    rw [Nat.div_self ha] at top
    exact mem_range.mpr top
  have matchL (c : Cell u) (hc : c ∈ R) :
      ∃ i : Block u, i.1 = c.1 ∧ w c ∈ Ico (x i) (x i+4) := by
    apply row_cover hp
    by_contra miss
    have hole : w c ∈ L := mem_biUnion.mpr ⟨c.1,mem_univ _,mem_sdiff.mpr ⟨fit c,miss⟩⟩
    exact (mem_filter.mp hc).2 (mem_union.mpr (.inl (mem_union.mpr (.inl hole))))
  have matchF (c : Cell u) (hc : c ∈ R) :
      ∃ j : Long u, j.val.1 = c.2 ∧ w c ∈ Ico (z j) (z j+4) := by
    apply col_cover hp
    · by_contra miss
      rw [Nat.add_assoc] at miss
      have hole : w c ∈ F := mem_biUnion.mpr ⟨c.2,mem_univ _,mem_sdiff.mpr ⟨fit c,miss⟩⟩
      exact (mem_filter.mp hc).2 (mem_union.mpr (.inl (mem_union.mpr (.inr hole))))
    · exact fun h => (mem_filter.mp hc).2 (mem_union.mpr (.inr h))
  have loc (i : Block u) (j : Long u) (c : Cell u) (hc : c ∈ hits x w R i)
      (hj : w c ∈ Ico (z j) (z j+4)) : c = (i.1,j.val.1) := by
    obtain ⟨hr,hi⟩ := mem_filter.mp hc
    obtain ⟨l,hl,e⟩ := matchL c hr
    obtain ⟨r,hr,f⟩ := matchF c hr
    simp only [mem_Ico] at hi hj e f
    have el : l = i := by
      by_contra ne
      rcases first_sep hp l i ne with h|h <;> dsimp only at h <;> omega
    have er : r = j := by
      by_contra ne
      rcases last_sep hp r j ne with h|h <;> dsimp only at h <;> omega
    subst l r
    exact Prod.ext hl.symm hr.symm
  have top (i : Block u) : x i+4 ≤ H := by
    have bound := scale_top ha hp (initial i)
    change x i + 4*a/a ≤ H at bound
    rwa [Nat.mul_div_cancel _ ha] at bound
  exact ⟨⟨x,z,w,R,top,first_sep hp,last_sep hp,
    fun c hc => by obtain ⟨i,_,h⟩ := matchL c hc; exact ⟨i,h⟩,
    fun c hc => by obtain ⟨j,_,h⟩ := matchF c hc; exact ⟨j,h⟩,
    fun i c hc d hd j h k => (loc i j c hc h).trans (loc i j d hd k).symm⟩,rfl,size⟩

end DSA.Hardness.Grid.WallGeometry
