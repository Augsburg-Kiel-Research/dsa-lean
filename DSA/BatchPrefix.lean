/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchBins

@[expose] public section

/-!
# Rounding by prefixes

A matching on the split masses rounds every prefix simultaneously.
Tight bins of a prefix must be matched inside the prefix. All matches
from that prefix use bins below its rounded-up total.
-/
namespace DSA.Batch
open Finset

variable {ι κ : Type} [Fintype ι] [LinearOrder ι]
variable {v : ι → ℝ} {S : Finset ι}

omit [LinearOrder ι] in
theorem mass_le (hn : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ 1) (S : Finset ι) :
    0 ≤ ∑ i ∈ S, v i ∧ ∑ i ∈ S, v i ≤ Fintype.card ι := by
  refine ⟨sum_nonneg fun i _ => hn i,?_⟩
  have hb := sum_le_card_nsmul S v 1 fun j _ => hu j
  rw [nsmul_eq_mul,mul_one] at hb
  exact hb.trans (Nat.cast_le.mpr (card_le_univ _))

theorem bin_upper (hn : ∀ i, 0 ≤ v i) (hs : Initial S) {k : ℕ} {i : ι}
    (hi : i ∈ S) (hp : 0 < part v k i) : k < ⌈∑ j ∈ S, v j⌉₊ := by
  have hh := hp.trans_le (single_le_sum (f := part v k)
    (fun j _ => part_nonneg hn k j) hi)
  rw [part_sum v k hs] at hh
  by_contra! h
  have hv := (Nat.le_ceil _).trans (Nat.cast_le.mpr h : (⌈∑ j ∈ S, v j⌉₊:ℝ) ≤ k)
  rw [fill,min_eq_left (hv.trans (le_add_of_nonneg_right zero_le_one)),min_eq_left hv,
    sub_self] at hh
  exact lt_irrefl _ hh

theorem bin_full (hn : ∀ i, 0 ≤ v i) (hs : Initial S) {k : ℕ}
    (hk : k < ⌊∑ j ∈ S, v j⌋₊) :
    ∑ i, part v k i = 1 ∧ ∀ i, 0 < part v k i → i ∈ S := by
  have hb : (k:ℝ)+1 ≤ ∑ j ∈ S, v j :=
    le_trans (by exact_mod_cast hk : (k:ℝ)+1 ≤ ⌊∑ j ∈ S, v j⌋₊)
      (Nat.floor_le (sum_nonneg fun i _ => hn i))
  have he : ∑ i ∈ S, part v k i = 1 := by
    rw [part_sum v k hs,fill,min_eq_right hb,min_eq_right
      ((le_add_of_nonneg_right zero_le_one).trans hb)]
    abel
  have hl : ∑ i, part v k i ≤ 1 := by
    rw [part_sum v k (fun _ _ _ _ => mem_univ _)]
    exact fill_le _ _
  refine ⟨le_antisymm hl (he.ge.trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => part_nonneg hn k i))),?_⟩
  intro i hi
  by_contra hm
  have hw : ∑ j ∈ insert i S, part v k j ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => part_nonneg hn k j)).trans hl
  rw [sum_insert hm,he] at hw
  linarith

variable [Fintype κ] [DecidableEq κ]

def chosen (f : ι → κ) (d : κ) (S : Finset ι) := (S.filter fun i => f i = d).card

theorem round_prefixes (w : ι → κ → ℝ) (hn : ∀ i d, 0 ≤ w i d)
    (hr : ∀ i, ∑ d, w i d = 1) :
    ∃ f : ι → κ, (∀ i, 0 < w i (f i)) ∧ ∀ d S, Initial S →
      |(chosen f d S:ℝ) - ∑ i ∈ S, w i d| < 1 := by
  let v (d : κ) (i : ι) := w i d
  have hu (d : κ) (i : ι) : v d i ≤ 1 :=
    (single_le_sum (f := w i) (fun j _ => hn i j) (mem_univ d)).trans_eq (hr i)
  have hv (d : κ) (i : ι) : 0 ≤ v d i := hn i d
  let A (i : ι) (p : κ × Fin (Fintype.card ι)) := part (v p.1) p.2.val i
  have hb (i : ι) : ∑ p, A i p = 1 := by
    rw [Fintype.sum_prod_type,← hr i]
    exact sum_congr rfl fun d _ => part_total (hv d) (hu d) i
  have hc (p : κ × Fin (Fintype.card ι)) : ∑ i, A i p ≤ 1 := by
    unfold A
    rw [part_sum _ _ (fun _ _ _ _ => mem_univ _)]
    exact fill_le _ _
  obtain ⟨g,hg,hpos,hfull⟩ := assignment A
    (fun i p => part_nonneg (hv p.1) p.2 i) hb hc
  let f (i : ι) := (g i).1
  refine ⟨f,?_,?_⟩
  · intro i
    by_contra! h
    have he : v (g i).1 i = 0 := le_antisymm h (hn _ _)
    have h' := hpos i
    simp [A,part,he] at h'
  intro d S hs
  let y := ∑ i ∈ S, v d i
  let T := S.filter fun i => f i = d
  let bin (i : ι) := (g i).2.val
  obtain ⟨hy,hmax⟩ := mass_le (hv d) (hu d) S
  have htop : T.card ≤ ⌈y⌉₊ := by
    rw [← card_range ⌈y⌉₊]
    apply card_le_card_of_injOn bin
    · intro i hi
      obtain ⟨his,hd⟩ := mem_filter.mp hi
      subst d
      exact mem_range.mpr (bin_upper (hv _) hs his (hpos i))
    · intro i hi j hj he
      apply hg
      exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) (Fin.ext he)
  have hbot : ⌊y⌋₊ ≤ T.card := by
    rw [← card_range ⌊y⌋₊]
    apply card_le_card_of_surjOn bin
    intro k hk
    have hk' := mem_range.mp hk
    have hl := hk'.trans_le (Nat.floor_le_of_le hmax)
    obtain ⟨he,hmem⟩ := bin_full (hv d) hs hk'
    obtain ⟨i,hi⟩ := hfull (d,⟨k,hl⟩) he
    have h' := hpos i
    rw [hi] at h'
    exact ⟨i,mem_filter.mpr ⟨hmem i h',congrArg Prod.fst hi⟩,congrArg (fun p => p.2.val) hi⟩
  change |(T.card:ℝ) - y| < 1
  have hl : y < (T.card:ℝ)+1 :=
    (Nat.lt_floor_add_one y).trans_le (add_le_add_left (Nat.cast_le.mpr hbot) _)
  have hu' : (T.card:ℝ) < y+1 := (Nat.cast_le.mpr htop).trans_lt (Nat.ceil_lt_add_one hy)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end DSA.Batch
