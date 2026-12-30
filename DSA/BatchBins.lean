/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchMatching
public import DSA.Integer

@[expose] public section

/-!
# Splitting the fractional prefix counts into unit intervals

For each destination lay out its fractions consecutively on a line.
The mass of a prefix in bin k is the length it covers in [k,k+1).
-/
namespace DSA.Batch
open Finset

def fill (k : ℕ) (u : ℝ) := min u (k+1) - min u k

theorem fill_nonneg (k : ℕ) (u : ℝ) : 0 ≤ fill k u :=
  sub_nonneg.mpr (min_le_min_left _ (by linarith))

theorem fill_le (k : ℕ) (u : ℝ) : fill k u ≤ 1 := by
  unfold fill
  rcases le_total u k with h | h
  · rw [min_eq_left h]
    linarith [min_le_left u ((k:ℝ)+1)]
  · rw [min_eq_right h]
    linarith [min_le_right u ((k:ℝ)+1)]

theorem fill_mono (k : ℕ) {u v : ℝ} (h : u ≤ v) : fill k u ≤ fill k v := by
  rcases le_total u k with h' | h'
  · refine le_trans ?_ (fill_nonneg _ _)
    exact sub_nonpos.mpr ((min_le_left _ _).trans (le_min le_rfl h'))
  unfold fill
  rw [min_eq_right h',min_eq_right (h'.trans h)]
  exact sub_le_sub (min_le_min_right _ h) le_rfl

theorem fill_total {u : ℝ} {n : ℕ} (hu : 0 ≤ u) (hn : u ≤ n) :
    ∑ k : Fin n, fill k u = u := by
  rw [Fin.sum_univ_eq_sum_range (fun k => fill k u)]
  have he (k : ℕ) : fill k u = min u ((k+1:ℕ):ℝ) - min u k := by simp [fill]
  simp_rw [he]
  rw [sum_range_sub (fun k : ℕ => min u (k:ℝ)),Nat.cast_zero,min_eq_left hn,min_eq_right hu,sub_zero]

variable {ι κ : Type} [Fintype ι] [LinearOrder ι]
def Initial (S : Finset ι) := ∀ i ∈ S, ∀ j, j < i → j ∈ S

def start (v : ι → ℝ) (i : ι) := ∑ j ∈ univ.filter (· < i), v j
def part (v : ι → ℝ) (k : ℕ) (i : ι) :=
  fill k (start v i + v i) - fill k (start v i)

theorem part_nonneg {v : ι → ℝ} (hn : ∀ i, 0 ≤ v i) (k : ℕ) (i : ι) : 0 ≤ part v k i :=
  sub_nonneg.mpr (fill_mono _ (le_add_of_nonneg_right (hn i)))

theorem part_sum (v : ι → ℝ) (k : ℕ) {S : Finset ι} (hs : Initial S) :
    ∑ i ∈ S, part v k i = fill k (∑ i ∈ S, v i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hl⟩ := exists_max_image S id h
      have he : S.erase i = univ.filter (· < i) := by
        ext j
        simp only [mem_erase,mem_filter,mem_univ,true_and]
        exact ⟨fun ⟨hn,hj⟩ => lt_of_le_of_ne (hl j hj) hn,
          fun hj => ⟨hj.ne,hs i hi _ hj⟩⟩
      have hinit : Initial (S.erase i) := by
        rw [he]
        intro j hj l hl
        exact mem_filter.mpr ⟨mem_univ _,hl.trans (mem_filter.mp hj).2⟩
      rw [← sum_erase_add _ _ hi,ih _ (erase_ssubset hi) hinit,← sum_erase_add S v hi,
        part,start,he]
      abel
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty,sum_empty,fill,min_eq_left (by positivity),
        min_eq_left (by positivity),sub_zero]

theorem part_total {v : ι → ℝ} (hn : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ 1) (i : ι) :
    ∑ k : Fin (Fintype.card ι), part v k i = v i := by
  have ha : 0 ≤ start v i := sum_nonneg (fun _ _ => hn _)
  have he : start v i + v i ≤ Fintype.card ι := by
    let s := univ.filter (· < i)
    have h : i ∉ s := by simp [s]
    have hb := sum_le_card_nsmul (insert i s) v 1 fun j _ => hu j
    rw [sum_insert h,nsmul_eq_mul,mul_one,add_comm] at hb
    exact hb.trans (Nat.cast_le.mpr (card_le_univ _))
  simp only [part,sum_sub_distrib]
  rw [fill_total (add_nonneg ha (hn i)) he,
      fill_total ha ((le_add_of_nonneg_right (hn i)).trans he)]
  abel

end DSA.Batch
