/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HomeRule
public import DSA.SweepWeights

@[expose] public section

/-!
# Realizing the ranked family as intervals

For rounding groups, replace each elementary slot by its position in
the order of slots. Real and virtual requests occupy a consecutive
nonempty set of positions. Their heights are the rounded heights,
without the enlargement used for the comparison.
-/

namespace DSA.Parameters.Trial
open Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) {q : Ranked ι} {s t : ℚ}

noncomputable abbrev ranks :=
  Ranked.family T.envelopes (markSize D) (error D) T.root (stages D)

theorem ranked_iff : q ∈ T.rankedAt T.root t ↔ q ∈ T.ranks ∧ q.Active T.envelopes t := by
  classical
  exact mem_filter

theorem ranked_time (hq : q ∈ T.rankedAt T.root t) : t ∈ T.root.times := by
  obtain ⟨hv,ht⟩ := ranked_valid hq
  obtain ⟨U,hu,hsub,_⟩ := ancestor hv.2.1.node (Nat.zero_le _)
  rw [level_start.mp hu] at hsub
  exact hsub (hv.original ht).1

theorem ranked_occurs (hq : q ∈ T.ranks) : ∃ t, q ∈ T.rankedAt T.root t := by
  have hv := Ranked.mem_family.mp hq
  obtain ⟨i,d,U,_|V⟩ := q
  · exact ⟨T.envelopes.start i,T.ranked_iff.mpr ⟨hq,
      level_inside T.root_starts hv.2.1.node hv.2.1.job,T.envelopes.active_start i⟩⟩
  · obtain ⟨t,ht⟩ := (mem_children.mp hv.2.2.2.2.1).1
    exact ⟨t,T.ranked_iff.mpr ⟨hq,ht⟩⟩

theorem root_job (hq : q ∈ T.ranks) : q.label ∈ T.root.jobs := by
  obtain ⟨_,ht⟩ := T.ranked_occurs hq
  exact (ranked_label ht).1

noncomputable def lifetime (q : Ranked ι) : Finset ℚ := by
  classical
  exact T.root.times.filter fun t => q ∈ T.rankedAt T.root t

theorem lifetime_mem : t ∈ T.lifetime q ↔ q ∈ T.rankedAt T.root t := by
  classical
  rw [lifetime,mem_filter,and_iff_right_of_imp T.ranked_time]

theorem lifetime_pos (hq : q ∈ T.ranks) : (T.lifetime q).Nonempty := by
  obtain ⟨t,ht⟩ := T.ranked_occurs hq
  exact ⟨t,T.lifetime_mem.mpr ht⟩

def clock (t : ℚ) := (T.root.times.filter fun s => s ≤ t).card

theorem clock_mono (h : s ≤ t) : T.clock s ≤ T.clock t :=
  card_le_card (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans h⟩)

theorem clock_le (hs : s ∈ T.root.times) : T.clock s ≤ T.clock t ↔ s ≤ t := by
  refine ⟨fun h => ?_,T.clock_mono⟩
  by_contra ht
  have hsub : (T.root.times.filter fun u => u ≤ t) ⊂ (T.root.times.filter fun u => u ≤ s) :=
    ⟨fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans (not_le.mp ht).le⟩,
    fun he => ht (mem_filter.mp (he (mem_filter.mpr ⟨hs,le_rfl⟩))).2⟩
  exact (card_lt_card hsub).not_ge h

noncomputable def firstSlot (q : Ranked ι) : ℕ := by
  classical
  exact if h : q ∈ T.ranks then T.clock ((T.lifetime q).min' (T.lifetime_pos h)) else 0

noncomputable def lastSlot (q : Ranked ι) : ℕ := by
  classical
  exact if h : q ∈ T.ranks then T.clock ((T.lifetime q).max' (T.lifetime_pos h)) else 0

noncomputable def rankedInstance : Instance (Ranked ι) where
  start q := T.firstSlot q
  stop q := ((T.lastSlot q + 1 : ℕ) : ℚ)
  height q := T.rounded.height q.label
  pos q := T.rounded.pos _
  valid q := by
    classical
    rw [Nat.cast_lt]
    apply Nat.lt_succ_of_le
    by_cases h : q ∈ T.ranks
    · simp only [firstSlot,lastSlot,dite_eq_left h]
      exact T.clock_mono (min'_le _ _ (max'_mem _ _))
    simp [firstSlot,lastSlot,h]

theorem ranked_instance_iff (hq : q ∈ T.ranks) (ht : t ∈ T.root.times) :
    T.rankedInstance.Active q (T.clock t) ↔ q ∈ T.rankedAt T.root t := by
  classical
  have hn := T.lifetime_pos hq
  have hl := T.lifetime_mem.mp (min'_mem _ hn)
  have hh := T.lifetime_mem.mp (max'_mem _ hn)
  change (↑(T.firstSlot q) ≤ (T.clock t : ℚ) ∧ (T.clock t : ℚ) < ↑(T.lastSlot q+1)) ↔ _
  rw [Nat.cast_le,Nat.cast_lt,Nat.lt_succ_iff,firstSlot,lastSlot,dite_eq_left hq,
    dite_eq_left hq,T.clock_le (T.ranked_time hl),T.clock_le ht]
  constructor
  · rintro ⟨hw,hz⟩
    exact T.ranked_iff.mpr ⟨hq,(Ranked.mem_family.mp hq).convex (error_pos T.large)
      ht (T.ranked_iff.mp hl).2 (T.ranked_iff.mp hh).2 hw hz⟩
  · intro hm
    exact ⟨min'_le _ _ (T.lifetime_mem.mpr hm),le_max' _ _ (T.lifetime_mem.mpr hm)⟩

end DSA.Parameters.Trial
