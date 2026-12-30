/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectHypothesis
public import DSA.ProjectGeometry
public import DSA.Bounds

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The depth hypothesis survives the replacement of real coordinates
by rational ones. Every clique in the new family lifts to a clique
in the old family. Its maximal left endpoint witnesses the old bound. -/

variable {ι : Type} {X : Instance ι} {p : Params} {y : ι → ℝ} {H : ℝ}

theorem preserved_depth {A : Finset ι} {q : ℕ} (h : AddressDepth X y A q)
    {f : ι → Seg}
    (same : ∀ i j, position X y i = position X y j → f i = f j)
    (sep : ∀ i j, y i + X.height i ≤ y j → (f i).2 ≤ (f j).1) (x : ℚ) :
    depth (A.image f) x ≤ q := by
  let S := A.filter fun i => covers (f i) x
  have he : (A.image f).filter (covers · x) = S.image f := by
    ext I
    constructor
    · intro hm
      obtain ⟨hh,hx⟩ := mem_filter.mp hm
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image_of_mem _ hi,hx⟩
  rw [depth,he]
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi,hy⟩ := exists_max_image S y hn
    have hu : S.image (position X y) ⊆
        (A.image (position X y)).filter (fun I => I.1 ≤ y i ∧ y i < I.2) := by
      intro I hmem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hj).1,hy j hj,?_⟩
      by_contra! hab
      exact ((mem_filter.mp hj).2.2.trans_le (sep j i hab)).not_ge (mem_filter.mp hi).2.1
    let g (I : ℝ × ℝ) : Seg :=
      if e : ∃ i, position X y i = I then f e.choose else (0,0)
    have hh : S.image f ⊆ (S.image (position X y)).image g := by
      intro I hmem
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      refine mem_image.mpr ⟨_,mem_image_of_mem _ hj,?_⟩
      have hh : ∃ i, position X y i = position X y j := ⟨j,rfl⟩
      unfold g
      rw [dite_eq_left hh]
      exact same _ _ hh.choose_spec
    exact (card_le_card hh).trans (card_image_le.trans ((card_le_card hu).trans (h _)))
  simp [not_nonempty_iff_eq_empty.mp hn]

variable [Fintype ι]

def snap (X : Instance ι) (x : ℝ) : ℚ :=
  (⌊(X.denominator:ℝ)*x⌋₊:ℚ) / X.denominator

theorem snap_nonneg (X : Instance ι) (x : ℝ) : 0 ≤ snap X x :=
  div_nonneg (Nat.cast_nonneg _) X.grid_pos.le

theorem snap_le (X : Instance ι) (hx : 0 ≤ H) : (snap X H : ℝ) ≤ H := by
  have hd : (0:ℝ) < X.denominator := Nat.cast_pos.mpr X.denominator_pos
  rw [snap,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_le_iff₀' hd]
  exact Nat.floor_le (mul_nonneg hd.le hx)

theorem snap_sep (hy : X.Fits y H) (i : ι) (x : ℝ)
    (hx : y i + X.height i ≤ x) : snap X (y i) + X.height i ≤ snap X x := by
  have hd : (0:ℝ) < X.denominator := Nat.cast_pos.mpr X.denominator_pos
  have hi : (X.denominator:ℚ) * X.height i = X.numerators i := X.common_grid i
  have hr : (X.denominator:ℝ) * (X.height i:ℝ) = X.numerators i := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_left hx hd.le
  rw [mul_add,hr] at hh
  have hl := Nat.floor_mono hh
  rw [Nat.floor_add_natCast (mul_nonneg hd.le (hy.bottom i))] at hl
  apply le_of_mul_le_mul_left _ X.grid_pos
  rw [snap,snap,mul_add,mul_div_cancel₀ _ X.grid_pos.ne',mul_div_cancel₀ _ X.grid_pos.ne',hi]
  exact_mod_cast hl

theorem snap_fits (hy : X.Fits y H) :
    X.Fits (fun i => (snap X (y i) : ℝ)) (snap X H) := by
  refine ⟨by exact_mod_cast snap_nonneg X H,fun i => by exact_mod_cast snap_nonneg X (y i),
    fun i => by exact_mod_cast snap_sep hy i H (hy.top i),?_⟩
  intro i j hn hm
  rcases hy.sep _ _ hn hm with he|he
  · left; exact_mod_cast snap_sep hy i _ he
  right; exact_mod_cast snap_sep hy j _ he

theorem snap_one (hy : X.Fits y H) (hx : X.peak = 1) : 1 ≤ snap X H := by
  have hh := (snap_fits hy).peak_le
  rw [hx] at hh
  exact_mod_cast hh

end
end DSA.Project
