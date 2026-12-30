/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridOutput
public import DSA.Hardness.GridScalePadding

@[expose] public section

/-!
# Formula inputs to the two grid reductions

The number of extra matching rows is arbitrary subject to the grid
dimensions. The default instantiations choose the smallest side
supporting all rows from the formula.
-/

namespace DSA.Hardness.Triples.GridPadding

variable {M V d L p : ℕ} (F : Formula M V)

def smallWith (s : Grid.Scale (21*M+p) d L) :=
  s.small (values p F) (witnesses p F)

def largeWith (s : Grid.Scale (21*M+p) d L) :=
  s.large (values p F) (witnesses p F)

def smallOutput (hM : 0 < M) := smallWith F (scale hM)
def largeOutput (hM : 0 < M) := largeWith F (scale hM)

theorem smallWith_peak (s : Grid.Scale (21*M+p) d L) :
    (smallWith F s).input.peak = ((4*(2*d^2)*(42*3^d) : ℕ) : ℚ) :=
  s.small_peak_eq (canonical_lists p F)

theorem largeWith_peak (s : Grid.Scale (21*M+p) d L) :
    (largeWith F s).input.peak = ((4*(2*d^2)*(420*L*3^d) : ℕ) : ℚ) :=
  s.large_peak_eq (canonical_lists p F)

theorem small_exact_peak (hM : 0 < M) :
    (smallOutput F hM).input.peak = (smallPeak M : ℚ) :=
  smallWith_peak F (scale hM)

theorem large_exact_peak (hM : 0 < M) :
    (largeOutput F hM).input.peak = (largePeak M : ℚ) :=
  largeWith_peak F (scale hM)

variable {F}

theorem plan (p : ℕ) {a : Fin V → Bool} (ha : F.Satisfies a) :
    Nonempty (Plan (values p F) (witnesses p F) 1) := by
  obtain ⟨A,hA,hq⟩ := padded_perfect p F ha
  exact plan_of_matching _ (by omega) (canonical_lists p F) A hA hq

theorem smallWith_yes (s : Grid.Scale (21*M+p) d L)
    {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (smallWith F s).Packed y (4*(2*d^2)*(42*3^d)) := by
  obtain ⟨t⟩ := plan p ha
  exact s.small_yes t

theorem largeWith_yes (s : Grid.Scale (21*M+p) d L)
    {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (largeWith F s).Packed y (4*(2*d^2)*(420*L*3^d)) := by
  obtain ⟨t⟩ := plan p ha
  exact s.large_yes t

theorem small_yes (hM : 0 < M) {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (smallOutput F hM).Packed y (smallPeak M) :=
  smallWith_yes (scale hM) ha

theorem large_yes (hM : 0 < M) {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (largeOutput F hM).Packed y (largePeak M) :=
  largeWith_yes (scale hM) ha

end DSA.Hardness.Triples.GridPadding
