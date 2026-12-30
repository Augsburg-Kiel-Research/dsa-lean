/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionLocations

@[expose] public section

/-!
# Acceptance of a trial with the original boxes
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address Sweep.Seats Time
open scoped Classical

variable {ι γ : Type} [Fintype ι] [Fintype γ] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {g : Ranked ι → Choice D} {a x : ι → Choice D}
    {z : ι → Choice D → ℚ} {Y : Instance γ} {f : γ → Dest D} {t : ℚ}

theorem scaled_starts (T : Trial X D H) (hc : Box.Compressed X (tau D) (small X D) Y) :
    ∀ i, (scaled T Y).start i ∈ T.root.times := by
  rintro (i|b)
  · exact X.start_elementary i
  · obtain ⟨i,_,he⟩ := hc.starts b
    change Y.start b ∈ T.root.times
    rw [he]
    exact X.start_elementary i

theorem location_load (hg : T.GridPlacement g a) (hh : 1 ≤ H)
    (hp : Plan T g z) (hx : Chosen T z x) (hf : Routed T z Y f)
    (ht : t ∈ T.root.times) (c : Shared D) :
    ∑ i ∈ (scaled T Y).live t,
      (if location T a x f i = .inl c then (scaled T Y).height i else 0) ≤ budget c := by
  let d := number D c
  have hd : shared D d = .inl c := congrArg Sum.inl ((number D).symm_apply_apply c)
  have he := cell_cost hg hh hp hx hf ht d
  rw [show (number D).symm d = c from (number D).symm_apply_apply c] at he
  refine le_trans (le_of_eq ?_) he
  rw [Instance.live,sum_filter,Fintype.sum_sum_type]
  congr 1
  · rw [active,sum_filter,Finset.sum_subtype (rest X D) (fun _ => Iff.rfl)]
    simp only [charge,hd]
    rfl
  · unfold Box.Availability.load
    refine sum_congr rfl fun b _ => ?_
    change (if Y.Active b t then
      (if shared D (f b) = .inl c then Y.height b / scale D H else 0) else 0) = _
    simp only [←hd,(shared D).injective.eq_iff]

theorem scaled_admissible (hc : Box.Compressed X (tau D) (small X D) Y)
    (hg : T.GridPlacement g a) (hh : 1 ≤ H) :
    ∃ r, (layout T.large (scaled T Y)).Admissible (scaled T Y) (cap D) r := by
  obtain ⟨z,hp⟩ := hg.placement.restore T.root_starts
  obtain ⟨x,hx⟩ := choose_individuals hp
  obtain ⟨f,hf⟩ := route_boxes hc hp hh
  let Z := scaled T Y
  have hs := scaled_starts T hc
  refine ⟨_,Address.admissible T.large Z (location T a x f) (location_legal hc hg hh hp hx f) ?_ ?_⟩
  · intro i j hn hm
    rcases le_total (Z.start i) (Z.start j) with he|he
    · exact location_compat hg hp hx hf (hs j) i j hn ⟨he,hm.2⟩ (Z.active_start j)
    · exact location_compat hg hp hx hf (hs i) i j hn (Z.active_start i) ⟨he,hm.1⟩
  · intro t c
    by_cases hn : (Z.live t).Nonempty
    · obtain ⟨i,hi,hl⟩ := exists_max_image (Z.live t) Z.start hn
      refine le_trans ?_ (location_load hg hh hp hx hf (hs i) c)
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Z.mem_live.mpr ⟨hl j hj,(Z.mem_live.mp hi).1.trans_lt (Z.mem_live.mp hj).2⟩
      · intro j _ _
        split
        · exact (Z.pos j).le
        · exact le_rfl
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      exact budget_nonneg T.large c

end DSA.Reduction
