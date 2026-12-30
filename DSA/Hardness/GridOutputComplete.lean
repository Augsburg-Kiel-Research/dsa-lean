/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridGap
public import DSA.Hardness.GridOutputFiller

@[expose] public section

/-!
# Constant load preserves both grid gaps

These statements apply in particular to the smaller and larger formula
outputs. The new requests keep all original heights and the same peak.
Their number is bounded by the respective test window in the filler
count theorems.
-/

namespace DSA.Hardness.Triples.GridPadding.Gap

variable {I : Type} [Fintype I] {P : Prefix I} {K : ℕ} {γ : ℝ} {yes no : Prop}
    (h : Gap P K γ yes no)
include h

theorem fill : Gap (P.fill K) K γ yes no where
  peak := P.fill_peak K h.peak
  accept hy := by
    obtain ⟨y,hp⟩ := h.accept hy
    exact P.fill_packed K hp
  reject hn H hf := h.reject hn H (P.fill_project K hf)

theorem fill_load {t : ℚ} (ht : 0 ≤ t) (he : t < ((P.T+1 : ℕ) : ℚ)) :
    (P.fill K).input.load t = K :=
  P.fill_load_rat K h.peak ht he

theorem fill_iff (H : ℝ) : (P.fill K).input.Feasible H ↔ P.input.Feasible H :=
  P.fill_feasible_iff K h.peak H

end DSA.Hardness.Triples.GridPadding.Gap
