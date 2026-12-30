/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectHypothesis

@[expose] public section

namespace DSA.Project.Pivot

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}

variable {C : Finset ℚ}

def crossing (X : Instance ι) (p : Params) (c : ℚ) : Finset ι :=
  univ.filter fun i => X.height i ≤ p.η ∧ X.start i < c ∧ c < X.stop i

def light (X : Instance ι) (p : Params) (C : Finset ℚ) :=
  ∀ c ∈ C, ∑ i ∈ crossing X p c, X.height i ≤ p.b

def ignored (X : Instance ι) (p : Params) (C : Finset ℚ) := C.biUnion (crossing X p)

def part (C : Finset ℚ) (t : ℚ) := (C.filter (· ≤ t)).card

theorem monotone (C : Finset ℚ) : Monotone (part C) := by
  intro t u h
  exact card_le_card (monotone_filter_right _ fun _ _ he => le_trans he h)

theorem stays {i : ι} (hi : i ∉ ignored X p C) (he : X.height i ≤ p.η)
    {t : ℚ} (ht : X.Active i t) : part C t = part C (X.start i) := by
  refine le_antisymm (card_le_card ?_) (monotone C ht.1)
  intro c hc
  obtain ⟨hm,hl⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hm, le_of_not_gt fun h => hi ?_⟩
  exact mem_biUnion.mpr ⟨c,hm,mem_filter.mpr ⟨mem_univ _,he,h,hl.trans_lt ht.2⟩⟩

omit [Fintype ι] in
theorem sum_union_bound (X : Instance ι) (s a b : Finset ι) (h : s ⊆ a ∪ b) :
    ∑ i ∈ s, X.height i ≤ ∑ i ∈ a, X.height i + ∑ i ∈ b, X.height i := by
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (X.pos i).le)).trans
    (le_add_of_nonneg_right (sum_nonneg fun i _ => (X.pos i).le))

theorem ignored_bound (h : light X p C) (t : ℚ) :
    ∑ i ∈ X.live t ∩ ignored X p C, X.height i ≤ 2*p.b := by
  have left : ∃ A : Finset ι, (∑ i ∈ A, X.height i) ≤ p.b ∧
      ∀ c ∈ C, c ≤ t → ∀ i ∈ crossing X p c, X.Active i t → i ∈ A := by
    by_cases hn : (C.filter (· ≤ t)).Nonempty
    · obtain ⟨u,hu,hm⟩ := exists_max_image _ id hn
      obtain ⟨hu,hl⟩ := mem_filter.mp hu
      refine ⟨_,h u hu,fun c hc hct i hi ht => ?_⟩
      obtain ⟨hi,he,hs,_⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,he,hs.trans_le (hm c (mem_filter.mpr ⟨hc,hct⟩)),hl.trans_lt ht.2⟩
    · exact ⟨∅, by simpa using p.bp.le, fun c hc hct => (hn ⟨c,mem_filter.mpr ⟨hc,hct⟩⟩).elim⟩
  have right : ∃ A : Finset ι, (∑ i ∈ A, X.height i) ≤ p.b ∧
      ∀ c ∈ C, t < c → ∀ i ∈ crossing X p c, X.Active i t → i ∈ A := by
    by_cases hn : (C.filter (t < ·)).Nonempty
    · obtain ⟨u,hu,hm⟩ := exists_min_image _ id hn
      obtain ⟨hu,hl⟩ := mem_filter.mp hu
      refine ⟨_,h u hu,fun c hc hct i hi ht => ?_⟩
      obtain ⟨hi,he,_,hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,he,ht.1.trans_lt hl,lt_of_le_of_lt (hm c (mem_filter.mpr ⟨hc,hct⟩)) hs⟩
    · exact ⟨∅, by simpa using p.bp.le, fun c hc hct => (hn ⟨c,mem_filter.mpr ⟨hc,hct⟩⟩).elim⟩
  obtain ⟨A,ha,hA⟩ := left
  obtain ⟨B,hb,hB⟩ := right
  rw [two_mul]
  refine (sum_union_bound X _ A B ?_).trans (add_le_add ha hb)
  intro i hi
  obtain ⟨ht,hi⟩ := mem_inter.mp hi
  obtain ⟨c,hc,hi⟩ := mem_biUnion.mp hi
  cases le_or_gt c t with
  | inl he => exact mem_union_left _ (hA c hc he i hi (X.mem_live.mp ht))
  | inr he => exact mem_union_right _ (hB c hc he i hi (X.mem_live.mp ht))

end
end DSA.Project.Pivot
