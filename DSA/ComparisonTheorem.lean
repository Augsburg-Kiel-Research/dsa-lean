/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BandPanels
public import DSA.MaskPanels
public import DSA.ReserveScoreEstimates

@[expose] public section

/-!
# The comparison theorem

The same choice of draws gives the reserve and band estimates throughout
the time tree. These choices only witness acceptance. The deterministic
search receives no packing, draws, ranked requests or fractional solution.
-/

namespace DSA.Parameters.Trial
open Finset

variable {ι : Type} [Fintype ι] (X : Instance ι) {ε : ℚ}

theorem draws_exist (D : ℕ) : DrawsExist X D := by
  intro H T y h
  obtain ⟨z,hb,hm⟩ := paired_tests h.band_local (T.mask_local y) y
  have hw (t : ℚ) (ht : t ∈ T.root.times) :=
    h.estimates_of_tests z ht (mask_tests hm t)
  exact ⟨z,hw,fun t ht => h.all_bands z ht (hw t ht) (h.band_tests hb t)⟩

theorem ranked_comparison (ε : ℚ) : RankedComparison X ε :=
  ranked_of_draws (draws_exist X _)

/-- The approximation guarantee for every correct implementation of the
trial preparation. The count is for extensions, before machine costs. -/
theorem sweep_guarantee [Nonempty ι] (hε : 0 < ε)
    (make : ℚ → Sweep.Trial ι)
    (hp : ∀ H (T : Trial X (Sweep.D ε) H), T.Prepared (make H)) :
    (∃ C y, Sweep.search X ε (error (Sweep.D ε)) (tau (Sweep.D ε)) make = some (C, y) ∧
      X.Approx (1+ε) (fun i => (y i : ℝ)) C) ∧
    ∑ i ∈ range (Sweep.lastTrial (Fintype.card ι) (Sweep.D ε) + 1),
      extensions (make (Sweep.guess X (Sweep.D ε) i)) ≤
      Machine.budget (searchExponent+1) 2 1025 (Rounding.accuracy ε) (Fintype.card ι) :=
  search_from_draws hε (draws_exist X _) make hp

/-- All finite nonempty input families admit a prepared sweep with the
stated approximation guarantee and extension count. -/
theorem sweep_exists [Nonempty ι] (hε : 0 < ε) :
    ∃ (make : ℚ → Sweep.Trial ι) (C : ℚ) (y : ι → ℚ),
      (∀ H (T : Trial X (Sweep.D ε) H), T.Prepared (make H)) ∧
      Sweep.search X ε (error (Sweep.D ε)) (tau (Sweep.D ε)) make = some (C, y) ∧
      X.Approx (1+ε) (fun i => (y i : ℝ)) C ∧
      ∑ i ∈ range (Sweep.lastTrial (Fintype.card ι) (Sweep.D ε) + 1),
        extensions (make (Sweep.guess X (Sweep.D ε) i)) ≤
        Machine.budget (searchExponent+1) 2 1025 (Rounding.accuracy ε) (Fintype.card ι) := by
  obtain ⟨make,hp⟩ := prepare_all X hε
  obtain ⟨⟨C,y,he,ha⟩,hc⟩ := sweep_guarantee X hε make hp
  exact ⟨make,C,y,hp,he,ha,hc⟩

end DSA.Parameters.Trial
