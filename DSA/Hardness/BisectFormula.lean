/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BisectFormulaTwin
public import DSA.Hardness.BisectFormulaMap

@[expose] public section

/-!
## Half-integral advice for the basic formula reduction

Every padded formula has a double cover, independently of whether it
is satisfiable. Consequently all requests of height at most U+1 can
be bisected and packed at the original peak. The same holds for the
constant-load variant, including the halves of every unit filler.
-/

namespace DSA.Hardness

namespace Prefix.Scale

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) {v W : Fin 3 → Fin m → Fin q}

theorem bisect_packed (plan : Plan v W 2) :
    ∃ y, ((p.reduction v W).halfUnits (210*L+1)).Packed y (2*K) := by
  obtain ⟨y,hy⟩ := p.duplicates plan
  exact ⟨_,p.front.P.halfUnits_of_twins (p.tests v W).tape _ _ p.prefix_above
    p.tests_below hy⟩

end Prefix.Scale

namespace Triples.Basic

variable {M V : ℕ} (F : Formula M V) (hM : 0 < M)

theorem bisect_packed :
    ∃ y, ((output F hM).halfUnits (210*bits M+1)).Packed y (2*peak M) := by
  obtain ⟨w,hw,hc⟩ := padded_cover (extra M) F
  obtain ⟨plan⟩ := plan_of_cover _ (by omega) (canonical_lists (extra M) F) w hw hc
  exact (scale hM).bisect_packed plan

theorem bisect_fill_packed :
    ∃ y, ((filled F hM).halfUnits (210*bits M+1)).Packed y (2*peak M) := by
  obtain ⟨y,hy⟩ := bisect_packed F hM
  exact (output F hM).halfUnits_fill _ _ (by omega) hy

/-- Bisection preserves the peak in both versions. -/
theorem bisect_peak :
    let c := 210*bits M+1
    ((output F hM).halve c).peak = peak M ∧ ((filled F hM).halve c).peak = peak M := by
  intro c
  rw [Prefix.half_peak, Prefix.half_peak, exact_peak, (constant_load F hM).1]
  exact ⟨rfl,rfl⟩

/-- The two optimal placements have integer numerators and denominator
two. Neither a satisfying assignment nor a bounded occurrence promise
is required. -/
theorem bisect_optimal :
    let c := 210*bits M+1
    (∃ y : (output F hM).Halves c → ℕ,
      ((output F hM).halve c).Optimal (fun i => (y i : ℝ)/2) (peak M)) ∧
    (∃ y : (filled F hM).Halves c → ℕ,
      ((filled F hM).halve c).Optimal (fun i => (y i : ℝ)/2) (peak M)) := by
  intro c
  obtain ⟨y,hy⟩ := bisect_packed F hM
  obtain ⟨z,hz⟩ := bisect_fill_packed F hM
  exact ⟨⟨y,Prefix.half_optimal _ _ (exact_peak F hM) hy⟩,
    ⟨z,Prefix.half_optimal _ _ (constant_load F hM).1 hz⟩⟩

end Triples.Basic
end DSA.Hardness
