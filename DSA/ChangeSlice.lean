/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePath

@[expose] public section

/-!
# Fractional intersections with grid cells

Truncating an address to a cell amounts to applying a monotone map
into the interval from zero to the cell width. Thus the truncated
spans remain disjoint, and the sum over cells telescopes.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {W : ℝ}

def slice (W : ℝ) (k : ℕ) (z : ℝ) :=
  min (((k+1:ℕ):ℝ)*W) z - min ((k:ℝ)*W) z

theorem slice_low (hw : 0 < W) {k : ℕ} {z : ℝ} (hz : z ≤ k*W) : slice W k z = 0 := by
  unfold slice
  push_cast
  rw [min_eq_right (by linarith : z ≤ (k+1:ℝ)*W),min_eq_right hz,sub_self]

theorem slice_high {k : ℕ} {z : ℝ} (hw : 0 < W) (hz : k*W + W ≤ z) : slice W k z = W := by
  unfold slice
  push_cast
  rw [min_eq_left (by linarith : (k+1:ℝ)*W ≤ z),min_eq_left (by linarith : (k:ℝ)*W ≤ z)]
  ring

theorem slice_mono (hw : 0 < W) (k : ℕ) : Monotone (slice W k) := by
  intro u v huv
  unfold slice
  push_cast
  have hh : k*W ≤ (k+1:ℝ)*W := by linarith
  rcases le_total u (k*W) with hu|hu
  · rw [min_eq_right (hu.trans hh),min_eq_right hu,sub_self]
    exact sub_nonneg.mpr (min_le_min_right _ hh)
  · rw [min_eq_left hu,min_eq_left (hu.trans huv)]
    exact sub_le_sub_right (min_le_min_left _ huv) _

theorem slice_floor (hw : 0 < W) (k : ℕ) (z : ℝ) : 0 ≤ slice W k z := by
  unfold slice
  push_cast
  exact sub_nonneg.mpr (min_le_min_right _ (by linarith))

theorem slice_cap (hw : 0 < W) (k : ℕ) (z : ℝ) : slice W k z ≤ W := by
  exact (slice_mono hw k (le_max_left z (k*W+W))).trans_eq
    (slice_high hw (le_max_right _ _))

theorem slice_sum {n : ℕ} {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ n*W) :
    ∑ k : Fin n, slice W k.val z = z := by
  rw [Fin.sum_univ_eq_sum_range (fun k => slice W k z)]
  unfold slice
  rw [sum_range_sub (fun k => min (k*W) z),min_eq_right hu]
  simp [min_eq_left hz]

def share (X : Instance ι) (y : ι → ℝ) (W : ℝ) (k : ℕ) (i : ι) :=
  slice W k (y i + X.height i) - slice W k (y i)

theorem share_nonneg (hw : 0 < W) (k : ℕ) (i : ι) : 0 ≤ share X y W k i :=
  sub_nonneg.mpr (slice_mono hw k (le_add_of_nonneg_right (X.height_pos i).le))

theorem share_sum {n : ℕ} (hi : 0 ≤ y i) (hu : y i + X.height i ≤ n*W) :
    ∑ k : Fin n, share X y W k.val i = X.height i := by
  have h := X.height_pos i
  unfold share
  rw [sum_sub_distrib,slice_sum (by linarith) hu,slice_sum hi (by linarith)]
  ring

theorem share_pos {k : ℕ} (hw : 0 < W) (h : 0 < share X y W k i) :
    k*W < y i+X.height i ∧ y i < k*W+W := by
  unfold share at h
  constructor
  · by_contra! hn
    rw [slice_low hw hn] at h
    linarith [slice_floor hw k (y i)]
  · by_contra! hn
    rw [slice_high hw hn] at h
    linarith [slice_cap hw k (y i+X.height i)]

theorem share_room (hw : 0 < W) (k : ℕ) {t : ℚ} (ht : ∀ i ∈ A, X.Active i t)
    (hy : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → X.Meet i j →
      Separate (y i) (X.height i) (y j) (X.height j)) :
    ∑ i ∈ A, share X y W k i ≤ W := by
  suffices ∀ z, (∀ i ∈ A, y i+X.height i ≤ z) →
      ∑ i ∈ A, share X y W k i ≤ slice W k z by
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hh⟩ := A.exists_max_image (fun i => y i+X.height i) hn
      exact (this _ hh).trans (slice_cap hw k _)
    · simpa [not_nonempty_iff_eq_empty.mp hn] using hw.le
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro z hz
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hm⟩ := A.exists_max_image y hn
      have hh (j : ι) (hj : j ∈ A.erase i) : y j + X.height j ≤ y i := by
        obtain ⟨hn,hj⟩ := mem_erase.mp hj
        exact (hy j hj i hi hn (X.meet_of_active (ht j hj) (ht i hi))).resolve_right
          (by linarith [hm j hj,X.height_pos i])
      have h := ih _ (erase_ssubset hi) (fun j hj => ht _ (mem_of_mem_erase hj))
        (fun j hj l hl => hy _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hl)) _ hh
      rw [← sum_erase_add _ _ hi,share]
      exact (add_le_add_left h _).trans (by linarith [slice_mono hw k (hz i hi)])
    · simpa [not_nonempty_iff_eq_empty.mp hn] using slice_floor hw k z

end
end DSA.Batch.Change
