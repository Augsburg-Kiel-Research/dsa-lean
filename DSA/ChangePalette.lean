/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeWords

@[expose] public section

/-!
# Mixed columns and words with arbitrary values in mixed columns
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {s b : ℕ} (col : ι → Fin s)

def Mixed (S A : Finset ι) (col : ι → Fin s) (c : Fin s) :=
  ∃ i ∈ A, ∃ j ∈ A, col i = c ∧ col j = c ∧ bit S i ≠ bit S j

def Spatial (A : Finset ι) (y : ι → ℝ) (col : ι → Fin s) :=
  ∀ i ∈ A, ∀ j ∈ A, col i < col j → y i ≤ y j

namespace Palette

variable (p : Palette S A y b)

def high (c : Fin s) := (A.filter fun i => col i ≤ c).sup p.rank

theorem le_high (hi : i ∈ A) {c : Fin s} (hc : col i ≤ c) :
    p.rank i ≤ p.high col c :=
  le_sup (f := p.rank) (mem_filter.mpr ⟨hi,hc⟩)

theorem high_mono : Monotone (p.high col) := by
  intro c d hcd
  exact Finset.sup_le fun i hi => p.le_high col (mem_filter.mp hi).1 ((mem_filter.mp hi).2.trans hcd)

theorem high_bound (c : Fin s) : p.high col c ≤ b+1 :=
  Finset.sup_le fun i hi => p.bound i (mem_filter.mp hi).1

variable {col}

theorem high_le (hc : Spatial A y col) (hi : i ∈ A) {c : Fin s} (h : c < col i) :
    p.high col c ≤ p.rank i := by
  refine Finset.sup_le fun j hj => ?_
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact p.mono _ hj _ hi (hc _ hj _ hi (lt_of_le_of_lt hj' h))

theorem high_paint (hc : Spatial A y col) (hi : i ∈ A) (hn : ¬Mixed S A col (col i)) :
    paint (p.high col (col i)) = bit S i := by
  have hn' : (A.filter fun j => col j ≤ col i).Nonempty :=
    ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
  obtain ⟨j,hj,h⟩ := exists_mem_eq_sup _ hn' p.rank
  obtain ⟨hj,hji⟩ := mem_filter.mp hj
  change p.high col (col i) = p.rank j at h
  rw [h]
  rcases hji.eq_or_lt with he|hl
  · exact (p.color j hj).trans (by_contra fun hne => hn ⟨j,hj,i,hi,he,rfl,hne⟩)
  · have he := le_antisymm (p.mono j hj i hi (hc j hj i hi hl))
      ((p.le_high col hi le_rfl).trans_eq h)
    exact he ▸ p.color i hi

theorem mixed_lt (hc : Spatial A y col) {c : Fin s} (h : Mixed S A col c) :
    0 < p.high col c ∧ ∀ d, d < c → p.high col d < p.high col c := by
  obtain ⟨i,hi,j,hj,hic,hjc,hd⟩ := h
  have h₁ := p.le_high col hi hic.le
  have h₂ := p.le_high col hj hjc.le
  have h₃ : p.rank i ≠ p.rank j := fun he => hd
    ((p.color i hi).symm.trans ((congrArg paint he).trans (p.color j hj)))
  refine ⟨by omega, fun d hdc => ?_⟩
  have := p.high_le hc hi (hdc.trans_eq hic.symm)
  have := p.high_le hc hj (hdc.trans_eq hjc.symm)
  omega

include p in
theorem mixed_count (hc : Spatial A y col) :
    (univ.filter (Mixed S A col)).card ≤ b+1 := by
  have h : Set.InjOn (p.high col) ↑(univ.filter (Mixed S A col)) := by
    intro c hx d hy he
    rcases lt_trichotomy c d with hl | heq | hg
    · exact False.elim <| ((p.mixed_lt hc (mem_filter.mp hy).2).2 _ hl).ne he
    · exact heq
    · exact False.elim <| ((p.mixed_lt hc (mem_filter.mp hx).2).2 _ hg).ne he.symm
  have hm : (univ.filter (Mixed S A col)).image (p.high col) ⊆ (range (b+2)).erase 0 := by
    intro n hn
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hn
    exact mem_erase.mpr ⟨(p.mixed_lt hc (mem_filter.mp hc').2).1.ne',mem_range.mpr (Nat.lt_succ_of_le (p.high_bound col c))⟩
  have hh := card_le_card hm
  rw [card_image_of_injOn h, card_erase_of_mem (mem_range.mpr (by omega : 0 < b+2)), card_range] at hh
  omega

theorem permissive (hc : Spatial A y col) (f : Fin s → Bool)
    (hf : ∀ c, ¬Mixed S A col c → paint (p.high col c) = f c) :
    ∃ g : Fin s → ℕ, Monotone g ∧ (∀ i, g i ≤ b+1) ∧ ∀ i, paint (g i) = f i := by
  let g (c : Fin s) := if paint (p.high col c) = f c then p.high col c else p.high col c - 1
  have hg (c : Fin s) : g c ≤ p.high col c := by unfold g; split <;> omega
  refine ⟨g, ?_, fun c => (hg c).trans (p.high_bound col c), ?_⟩
  · intro c d hcd
    rcases hcd.eq_or_lt with he|hl
    · exact he ▸ le_rfl
    apply (hg c).trans
    unfold g
    split
    · exact p.high_mono col hcd
    · rename_i hn
      have hh := (p.mixed_lt hc (not_not.mp (mt (hf d) hn))).2 _ hl
      omega
  · intro c
    unfold g
    split
    · assumption
    · rename_i hn
      have hh := (p.mixed_lt hc (not_not.mp (mt (hf c) hn))).1
      have he := paint_succ (p.high col c-1)
      rw [Nat.sub_add_cancel hh] at he
      rw [he] at hn
      cases h₁ : paint (p.high col c - 1) <;> cases h₂ : f c <;>
        simp_all only [Bool.not_false,Bool.not_true,not_true_eq_false]

end Palette

end
end DSA.Batch.Change
