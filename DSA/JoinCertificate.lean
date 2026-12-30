/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOperation

@[expose] public section

/-!
# A single costly join, or a certified approximation

The more general additive bound uses the maximum relative
increase of the normalized one-queue operations. This is the
unconditional part of the reduction. The local improvement
conjecture is only used later, as an explicit hypothesis.
-/

namespace DSA.Join.Copies
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {tag : ι → κ} {init : κ → ℕ} {u T l : ℚ}

theorem Plan.total (h : Plan X tag init u T l) {E : ℝ} (hE : 0 ≤ E)
    {N : ℕ} (hn : ∑ r, init r ≤ N)
    (hs : ∀ e g i, e ≤ init → Next X tag e g i →
      opt (normalized X tag g (each_pos X tag e i)) -
      opt (normalized X tag e (each_pos X tag e i)) ≤
      E * (normalized X tag e (each_pos X tag e i)).peak) :
    opt X ≤ opt (refineBy X tag init) + (N:ℝ)*(E*X.peak) := by
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (mul_nonneg hE (Rat.cast_nonneg.mpr X.peak_nonneg))) _)
  apply h.accumulate _ le_rfl
  intro e g i he hi
  have hh := hs e g i he hi
  rw [normalized_opt,normalized_opt,← sub_div,normalized_peak,Rat.cast_div,
    ← mul_div_assoc] at hh
  have hz := (div_le_div_iff_of_pos_right (Rat.cast_pos (K := ℝ) |>.mpr
      (each_pos X tag e i))).mp hh
  linarith

/-- All data for a witness come from an actual refinement state
and its successor. In particular its two peaks agree exactly. -/
def Costly (X : Instance ι) (tag : ι → κ) (init : κ → ℕ) (u T l : ℚ) (E : ℝ) : Prop :=
  ∃ e g i, e ≤ init ∧ ∃ hs : Next X tag e g i,
    let A := normalized X tag e (each_pos X tag e i)
    let B := normalized X tag g (each_pos X tag e i)
    Operation A B (hs.1.parent tag) (label tag g) (tag i) (T/u) ∧
    1/T ≤ A.peak ∧ A.peak ≤ 4/l ∧ E < (opt B - opt A)/A.peak

theorem Plan.certificate (h : Plan X tag init u T l) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hp : 0 < N) (hn : ∑ r, init r ≤ N) :
    opt X ≤ (1+a)*opt (refineBy X tag init) ∨ Costly X tag init u T l (a/N) := by
  by_cases hh : Costly X tag init u T l (a/N)
  · exact Or.inr hh
  left
  have hn' : 0 < (N:ℝ) := by positivity
  have hl := peak_le_opt (refineBy X tag init)
  rw [← (grouping X tag init).peak] at hl
  have hu : (N:ℝ) * (a / N * X.peak) = a * X.peak := by field_simp
  apply le_trans _ (show opt (refineBy X tag init) + (N:ℝ)*(a/N * X.peak) ≤ _ by
    rw [hu]; linarith [mul_le_mul_of_nonneg_left hl ha.le])
  apply h.total (by positivity) hn
  intro e g i he hs
  obtain ⟨hl,hu'⟩ := h.peak_range he hs
  have hk := (one_div_pos.mpr (h.positive.trans_le h.ratio)).trans_le hl
  by_contra! hbad
  exact hh ⟨e,g,i,he,hs,h.operation he hs,hl,hu',
    (lt_div_iff₀ (Rat.cast_pos.mpr hk)).mpr hbad⟩

end DSA.Join.Copies
