/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SixPlace
public import DSA.Hardness.SixSize
public import DSA.Hardness.ThreePadding

@[expose] public section

/-!
# The explicit six-height formula reduction

The padded lists and the square grid have the same size as in the
three-height construction. At width 24 every parent directly supplies
a room for the original three-height matching tests.
-/

namespace DSA.Hardness.Triples.ThreePadding

variable {M V : ℕ} (F : Formula M V) (hM : 0 < M)

def sixPeak (M : ℕ) := 48 * rows M

theorem six_side_pos (hM : 0 < M) : 0 < side M := lt_of_lt_of_le (by decide) (side_ge hM)

theorem six_peak_bounds (hM : 0 < M) :
    1008*M ≤ sixPeak M ∧ sixPeak M ≤ 1536*M := by
  have := row_bounds hM
  unfold sixPeak
  omega

def sixCalendar := Grid.sixTests (values (extra M) F) (witnesses (extra M) F)
  (bits M) (rows_pos hM)

def sixOutput := Grid.six (six_side_pos hM) (values (extra M) F) (witnesses (extra M) F)
  (bits M) (rows_pos hM)

theorem six_peak : (sixOutput F hM).input.peak = (sixPeak M : ℚ) :=
  Grid.six_peak (six_side_pos hM) (lists F) (bits M) (rows_pos hM) (rows_eq M)

theorem six_heights : (sixOutput F hM).heights = {5,6,7,12,24,48} :=
  Grid.six_heights (six_side_pos hM) _ _ _ _

theorem six_counts :
    Fintype.card (Grid.Job (side M) (Grid.Block (side M) ⊕ (sixCalendar F hM).Job)) =
      (56*bits M+25)*rows M+1 ∧
    (sixOutput F hM).T+1 = 56*bits M*rows M + 4*side M + 18 :=
  ⟨Grid.six_jobs (six_side_pos hM) _ _ _ _ (rows_eq M),
   Grid.six_slots (six_side_pos hM) _ _ _ _⟩

variable {F}

theorem six_yes {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (sixOutput F hM).Packed y (sixPeak M) := by
  obtain ⟨B,hi,hb⟩ := perfect ha
  obtain ⟨plan⟩ := plan_of_matching _ (size M) (lists F) B hi hb
  exact Grid.six_place (six_side_pos hM) plan (bits M) (rows_pos hM) (rows_eq M)

end DSA.Hardness.Triples.ThreePadding
