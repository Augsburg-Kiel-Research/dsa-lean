/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RedWindow

@[expose] public section

/-!
## The final scan before the red jobs leave

Count the m nominal even positions directly. Each gives a candidate
interval unless it is missing or is an exposed end. The occupied cells
of the snapshot are the union of the actual job intervals.
-/

namespace DSA.Hardness.Spacing.Line.Mark
open Finset
open Trimming (redTests mem_redTests ends)

variable {K D w m : ℕ} {s : Line (K+D) w} (d : s.Mark (2*m-1))

/-- The count needs no assumption on the colors of the unlisted jobs. -/
theorem candidate_count :
    m ≤ (redTests d.kept (2*m-1)).card + ((2*m-1)-d.kept.card) +
      ends d.kept {0} {2*m-1-1} := by
  let even := (range m).image (fun i => 2*i)
  let A := redTests d.kept (2*m-1)
  let B := range (2*m-1) \ d.kept
  let L := Trimming.left d.kept {0}
  let R := Trimming.right d.kept {2*m-1-1}
  have hcard : even.card = m := by
    unfold even
    rw [card_image_of_injective _ (by intro i j h; change 2*i = 2*j at h; omega), card_range]
  have hsub : even ⊆ (A ∪ B) ∪ (L ∪ R) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have := mem_range.mp hi
    by_cases hk : 2*i ∈ d.kept
    · by_cases hl : 2*i ∈ L
      · exact mem_union_right _ (mem_union_left _ hl)
      by_cases hr : 2*i ∈ R
      · exact mem_union_right _ (mem_union_right _ hr)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk, by omega, hl, hr⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hk⟩))
  have hB : B.card = (2*m-1)-d.kept.card := by
    unfold B
    rw [card_sdiff_of_subset d.limit, card_range]
  have bound := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le L R)))
  rw [hcard, hB] at bound
  exact bound

/-- The final scan uses the actual occupied unit cells. -/
def finalScan (htotal : s.all.card = 2*m-1) (hK : K = (2*m-1)*w) : Scan K D 1 where
  tested := redTests d.kept (2*m-1)
  lo := d.redLo
  hi := d.redHi
  top := d.red_top
  apart p hp q hq hne := d.red_disjoint p q hp hq hne
  busy _ := s.all.biUnion (fun x => Ico x (x+w))
  inside _ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hxy).2 (s.top x hx))
  load _ := by
    have hd : (↑s.all : Set ℕ).PairwiseDisjoint (fun x => Ico x (x+w)) := by
      intro x hx y hy hne
      refine disjoint_left.mpr ?_
      intro z hzx hzy
      have := mem_Ico.mp hzx
      have := mem_Ico.mp hzy
      rcases s.apart x hx y hy hne with h | h <;> omega
    rw [card_biUnion hd, sum_const_nat (m := w) (fun x _ => by simp [Nat.card_Ico])]
    exact (congrArg (· * w) htotal).trans hK.symm

/-- Inside the entire gap the only occupied cells belong to its own
red request. This equality holds even in a gap with unused space. -/
theorem occupied_gap (p : ℕ) (hp : p ∈ redTests d.kept (2*m-1)) :
    Ico (d.redLo p) (d.redHi p) ∩ s.all.biUnion (fun x => Ico x (x+w)) =
      Ico (d.x p) (d.x p + w) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hg, hb⟩ := mem_inter.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hb
    by_cases he : x = d.x p
    · rwa [he] at hxy
    have := mem_Ico.mp hg
    have := mem_Ico.mp hxy
    have := d.red_outside p hp x hx he
    omega
  · intro hy
    have := mem_Ico.mp hy
    have := d.red_bounds p hp
    exact mem_inter.mpr ⟨mem_Ico.mpr (by omega),
      mem_biUnion.mpr ⟨_, d.mem (mem_redTests hp).1, hy⟩⟩

theorem final_occupied (htotal : s.all.card = 2*m-1) (hK : K = (2*m-1)*w) :
    let scan := d.finalScan htotal hK
    ∀ p ∈ scan.tested, (Ico (scan.lo p) (scan.hi p) ∩ scan.busy 0).card = w := by
  intro scan p hp
  change (Ico (d.redLo p) (d.redHi p) ∩ s.all.biUnion (fun x => Ico x (x+w))).card = w
  rw [d.occupied_gap p hp, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem final_scan (htotal : s.all.card = 2*m-1) (hK : K = (2*m-1)*w) :
    ∃ scan : Scan K D 1,
      (∀ p ∈ scan.tested, (Ico (scan.lo p) (scan.hi p) ∩ scan.busy 0).card = w) ∧
      m ≤ scan.tested.card + ((2*m-1)-d.kept.card) + ends d.kept {0} {2*m-1-1} ∧
      (∀ p ∈ scan.tested, scan.lo p = d.redLo p ∧ scan.hi p = d.redHi p ∧
        p ∈ redTests d.kept (2*m-1)) := by
  exact ⟨d.finalScan htotal hK, d.final_occupied htotal hK, d.candidate_count,
    fun _ hp => ⟨rfl,rfl,hp⟩⟩

/-- At most D additional candidates are lost by requiring exact width. -/
theorem exact_count (htotal : s.all.card = 2*m-1) (hK : K = (2*m-1)*w) :
    m ≤ ((redTests d.kept (2*m-1)).filter (fun p => d.redHi p - d.redLo p = w)).card +
      ((2*m-1)-d.kept.card) + ends d.kept {0} {2*m-1-1} + D := by
  have hc : (redTests d.kept (2*m-1)).card ≤
      ((redTests d.kept (2*m-1)).filter (fun p => d.redHi p - d.redLo p = w)).card + D :=
    exact_rooms (d.finalScan htotal hK) (d.final_occupied htotal hK)
  have := d.candidate_count
  omega

end DSA.Hardness.Spacing.Line.Mark
