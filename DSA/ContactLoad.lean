/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactGrid

@[expose] public section

/-!
# Aggregate bound in one address cell
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {H : ℝ} {y : ι → ℝ}

theorem between (hy : X.Fits y H) {t : ℚ} (A : Finset ι) (ht : ∀ i ∈ A, X.Active i t)
    {l r : ℝ} (hlr : l ≤ r) (ha : ∀ i ∈ A, l ≤ y i ∧ y i + X.height i ≤ r) :
    l + total X A ≤ r := by
  induction A using Finset.strongInductionOn generalizing r with
  | _ A ih =>
    by_cases he : A.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image A y he
      have hh (j : ι) (hj : j ∈ A.erase i) : l ≤ y j ∧ y j + X.height j ≤ y i := by
        obtain ⟨hn,hj⟩ := mem_erase.mp hj
        exact ⟨(ha _ hj).1,(hy.sep _ _ hn (X.meet_of_active (ht j hj) (ht i hi))).resolve_right
          (not_le.mpr ((hm j hj).trans_lt (lt_add_of_pos_right _ (X.height_pos i))))⟩
      have he' := ih _ (erase_ssubset hi) (fun j hj => ht _ (mem_of_mem_erase hj)) (ha i hi).1 hh
      unfold total
      rw [← sum_erase_add _ _ hi,← add_assoc]
      exact (add_le_add_left he' _).trans (ha i hi).2
    · simpa [not_nonempty_iff_eq_empty.mp he,total] using hlr

variable (p : Params)

def col (y : ι → ℝ) (i : ι) := cell p (anchor p (y i))

theorem envelope (hy : X.Fits y H) {i : ι} (hi : X.height i ≤ p.u) :
    cut p (col p y i) ≤ anchor p (y i) ∧
    anchor p (y i)+(1+(p.a:ℝ))*X.height i ≤ cut p (col p y i)+(1+(p.a:ℝ))*p.W := by
  refine ⟨left p (anchor_pos p (hy.bottom i)),?_⟩
  have he := (mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr hi)
    (show 0 ≤ 1+(p.a:ℝ) by linarith [error p])).trans (allowance p)
  unfold col
  linarith [right p (anchor p (y i))]

variable [Fintype ι]

theorem cell_load (hy : X.Fits y H) {A : Finset ι} (ha : A ⊆ small p X) (b : ℕ) (t : ℚ) :
    total X ((active X A t).filter fun i => col p y i = b) ≤ p.W := by
  have hp : 0 < 1+(p.a:ℝ) := by linarith [error p]
  let l := cut p b/(1+(p.a:ℝ))
  have hs (i : ι) (hi : i ∈ (active X A t).filter fun i => col p y i = b) :
      l ≤ y i ∧ y i + X.height i ≤ l+p.W := by
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    have hh := envelope p hy (i := i) (mem_filter.mp (ha (mem_filter.mp hi).1)).2
    rw [hb] at hh
    refine ⟨(div_le_iff₀ hp).mpr (by rw [mul_comm];exact hh.1),?_⟩
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_add,show (1+(p.a:ℝ))*l = cut p b from mul_div_cancel₀ _ hp.ne']
    exact hh.2
  have h := between hy _ (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
    (le_add_of_nonneg_right (positive p).le) hs
  exact le_of_add_le_add_left h

end
end DSA.Batch.Contact
