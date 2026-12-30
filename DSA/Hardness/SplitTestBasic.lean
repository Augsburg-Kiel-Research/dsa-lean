/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BasicFill
public import DSA.Hardness.SplitTest

@[expose] public section

/-!
## Split packing certificates computed from a formula

The two address functions below take no satisfying assignment as input.
They witness optimality of the corresponding relaxations even when the
original instance has no packing at the peak.
-/

namespace DSA.Hardness

theorem Prefix.split_fill_card {J : Type} [Fintype J] (P : Prefix J) (c K : ℕ) :
    Fintype.card ((P.fill K).Parts c) =
      Fintype.card (P.Parts c) + Fintype.card (P.Extra K) := by
  have old (j : J) : (P.fill K).copies c (.inl j) = P.copies c j := rfl
  have unit (e : P.Extra K) : (P.fill K).copies c (.inr e) = 1 := by
    unfold copies
    split <;> rfl
  rw [Prefix.split_card, Prefix.split_card, Fintype.sum_sum_type]
  simp [old, unit]

namespace Triples.Basic

variable {M V c : ℕ} (F : Formula M V) (hM : 0 < M)

def splitAddress (hc : 210*bits M+1 ≤ c) : (output F hM).Parts c → ℕ :=
  (scale hM).splitAddress (canonical_lists _ F) hc

def splitFillAddress (hc : 210*bits M+1 ≤ c) : (filled F hM).Parts c → ℕ :=
  (scale hM).splitFillAddress (canonical_lists _ F) hc

theorem split_packed (hc : 210*bits M+1 ≤ c) :
    ((output F hM).splitAt c).Packed (splitAddress F hM hc) (peak M) :=
  (scale hM).splitAddress_packed (canonical_lists _ F) hc

theorem split_fill_packed (hc : 210*bits M+1 ≤ c) :
    ((filled F hM).splitAt c).Packed (splitFillAddress F hM hc) (peak M) :=
  (scale hM).splitFillAddress_packed (canonical_lists _ F) hc

theorem split_optimal (hc : 210*bits M+1 ≤ c) :
    ((output F hM).splitAt c).input.Optimal
      (fun i => (splitAddress F hM hc i : ℝ)) (peak M) ∧
    ((filled F hM).splitAt c).input.Optimal
      (fun i => (splitFillAddress F hM hc i : ℝ)) (peak M) :=
  ⟨Prefix.split_optimal _ _ (exact_peak F hM) (split_packed F hM hc),
    Prefix.split_optimal _ _ (constant_load F hM).1 (split_fill_packed F hM hc)⟩

theorem split_log :
    let c := 211*Nat.clog 2 (peak M)
    (∃ y, ((output F hM).splitAt c).Packed y (peak M)) ∧
    (∃ y, ((filled F hM).splitAt c).Packed y (peak M)) :=
  ⟨⟨_, split_packed F hM (scale hM).split_cutoff⟩,
    ⟨_, split_fill_packed F hM (scale hM).split_cutoff⟩⟩

/-- The extra labels contributed by filling are counted just once,
including when the specified cutoff exceeds the full peak. -/
theorem split_sizes (c : ℕ) :
    let bound := ((56*bits M+25)*rows M+3^start M-7) * (1680*rows M*bits M)
    Fintype.card ((output F hM).Parts c) ≤ bound ∧
    Fintype.card ((filled F hM).Parts c) ≤ bound + rows M * (56*bits M*rows M+16) := by
  have size := (scale hM).split_size (canonical_lists (extra M) F) c
  refine ⟨size, ?_⟩
  rw [filled, Prefix.split_fill_card]
  exact Nat.add_le_add size (constant_load F hM).2.2.2

end Triples.Basic
end DSA.Hardness
