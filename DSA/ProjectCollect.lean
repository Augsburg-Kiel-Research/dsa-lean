/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectTiles

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The projection which removes the uncovered pieces from the line.
It is monotone. On any interval entirely supported by retained pieces,
in particular on each fixed interval, it preserves length exactly. -/

variable {R I J : Seg} {C : Finset ℚ} {T K : Finset Seg}

theorem portion_symm (hi : Proper I) (hj : Proper J) : portion I J = portion J I := by
  by_cases ha : Apart I J
  · rw [ha.empty hi hj,ha.symm.empty hj hi]
  have hh := not_apart ha
  unfold portion cumulative
  rw [max_eq_left hh.2.le,max_eq_left hh.1.le,min_eq_right (max_le hh.2.le (le_of_lt hi)),
    min_eq_right (max_le hh.1.le (le_of_lt hj)),max_comm J.1 I.1,min_comm I.2 J.2]

def compact (K : Finset Seg) (x : ℚ) := ∑ I ∈ K, (cumulative I x - I.1)

theorem compact_mono (K : Finset Seg) : Monotone (compact K) :=
  fun _ _ h => sum_le_sum fun I _ => sub_le_sub (cumulative_mono I h) le_rfl

theorem compact_width (K : Finset Seg) (J : Seg) :
    compact K J.2 - compact K J.1 = ∑ I ∈ K, portion I J := by
  rw [compact,compact,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sub_sub_sub_cancel_right _ _ _

theorem compact_lower (h : Tiling R C T) (hk : K ⊆ T) (x : ℚ) : 0 ≤ compact K x := by
  apply sum_nonneg
  intro I hi
  exact sub_nonneg.mpr (le_min (le_of_lt (h.valid _ (hk hi))) (le_max_right ..))

theorem compact_upper (K : Finset Seg) (x : ℚ) :
    compact K x ≤ ∑ I ∈ K, width I := by
  apply sum_le_sum
  intro I hi
  exact sub_le_sub (min_le_left _ _) le_rfl

theorem Tiling.compact_eq (h : Tiling R C T) (hk : K ⊆ T) (hj : Proper J)
    (hs : Contains R J) (ha : ∀ I ∈ T, Overlap J I → I ∈ K) :
    compact K J.2 - compact K J.1 = width J := by
  rw [compact_width]
  calc
    _ = ∑ I ∈ K, portion J I := sum_congr rfl fun I hi => portion_symm (h.valid _ (hk hi)) hj
    _ = ∑ I ∈ T, portion J I := sum_subset hk (fun I hi hn =>
      (by_contra fun hp => hn (ha I hi (not_apart fun ha' => hp (ha'.empty hj (h.valid I hi))))))
    _ = width J := (h.portions J).trans (hs.portion_eq hj)

theorem Tiling.compact_tile (h : Tiling R C T) (hk : K ⊆ T) (hj : J ∈ K) :
    compact K J.2 - compact K J.1 = width J := by
  refine h.compact_eq hk (h.valid _ (hk hj)) (h.sub _ (hk hj)) ?_
  intro I hi ht
  by_cases he : I = J
  · exact he.symm ▸ hj
  exact ((h.dis _ (hk hj) _ hi (Ne.symm he)).no ht).elim

def retained (T F : Finset Seg) := T.filter fun I => 0 < depth F I.1

theorem retained_sub (T F : Finset Seg) : retained T F ⊆ T := filter_subset _ _

theorem Tiling.retained_hit (h : Tiling R C T) {F : Finset Seg} (he : endpoints F ⊆ C)
    (hi : I ∈ F) (hj : J ∈ T) (ht : Overlap I J) : J ∈ retained T F := by
  have hc := h.fixed hj (he (left_endpoint hi)) (he (right_endpoint hi)) ht
  apply mem_filter.mpr
  exact ⟨hj,card_pos.mpr ⟨I,mem_filter.mpr ⟨hi,hc.1,
    lt_of_lt_of_le (h.valid _ hj) hc.2⟩⟩⟩

theorem Tiling.compact_fixed (h : Tiling R C T) {F : Finset Seg} (he : endpoints F ⊆ C)
    (hi : I ∈ F) (hp : Proper I) (hs : Contains R I) :
    compact (retained T F) I.2 - compact (retained T F) I.1 = width I :=
  h.compact_eq (retained_sub _ _) hp hs fun _ hj ht => h.retained_hit he hi hj ht

end
end DSA.Project
