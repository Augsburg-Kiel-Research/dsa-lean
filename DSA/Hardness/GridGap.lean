/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridRead
public import DSA.Hardness.GridOutputFormula

@[expose] public section

/-!
# Both logarithmic gaps for bounded-occurrence formulas

The number of disjoint copies depends only on the source constants.
It works for both choices of the test width. The construction of
the output uses neither an assignment nor the optimum of the input.
-/

namespace DSA.Hardness.Triples.GridPadding

variable {M V b : ℕ} {β H : ℝ} {F : Formula M V}

theorem small_no (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (large : 150 ≤ fraction β 126 b * (side M : ℝ)^2)
    (hf : (smallOutput F hM).input.Feasible H) :
    (1+(fraction β 126 b/10752)/(Real.log (smallPeak M)/Real.log 2))*smallPeak M ≤ H :=
  (scale hM).small_gap (P := smallOutput F hM) (v := values (extra M) F)
    (fraction_pos hβ (by decide : 0 < 126) b).le large (small_exact_peak F hM)
    (deficit hM hb hβ bad) ((scale hM).small_read (size M) (lists F)) hf

theorem large_no (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (large : 150 ≤ fraction β 126 b * (side M : ℝ)^2)
    (hf : (largeOutput F hM).input.Feasible H) :
    (1+(fraction β 126 b/73920)/(Real.log (largePeak M)/Real.log 2))*largePeak M ≤ H :=
  (scale hM).large_gap (P := largeOutput F hM) (v := values (extra M) F)
    (fraction_pos hβ (by decide : 0 < 126) b).le large (large_exact_peak F hM)
    (deficit hM hb hβ bad) ((scale hM).large_read (size M) (lists F)) hf

structure Gap {I : Type} [Fintype I] (P : Prefix I) (K : ℕ) (γ : ℝ)
    (yes no : Prop) : Prop where
  peak : P.input.peak = K
  accept : yes → ∃ y, P.Packed y K
  reject : no → ∀ H, P.input.Feasible H →
    (1+γ/(Real.log K/Real.log 2))*K ≤ H

theorem small_result (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β) :
    let n := repeats β b
    Gap (smallOutput (F.replicate n) (Nat.mul_pos (repeats_pos β b) hM)) (smallPeak (n*M))
      (fraction β 126 b/10752) (∃ a, F.Satisfies a) (∀ a, β*M ≤ (F.violated a).card) :=
  ⟨small_exact_peak _ _,
    fun h => h.elim fun _ ha =>
      small_yes (F := F.replicate (repeats β b)) (Nat.mul_pos (repeats_pos β b) hM)
        (Formula.replicate_yes ha _),
    fun bad _ hf => small_no (F := F.replicate (repeats β b)) (Nat.mul_pos (repeats_pos β b) hM)
      (Formula.replicate_bounded hb _) hβ (Formula.replicate_bad bad _) (repeats_large hM hβ b) hf⟩

theorem large_result (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β) :
    let n := repeats β b
    Gap (largeOutput (F.replicate n) (Nat.mul_pos (repeats_pos β b) hM)) (largePeak (n*M))
      (fraction β 126 b/73920) (∃ a, F.Satisfies a) (∀ a, β*M ≤ (F.violated a).card) :=
  ⟨large_exact_peak _ _,
    fun h => h.elim fun _ ha =>
      large_yes (F := F.replicate (repeats β b)) (Nat.mul_pos (repeats_pos β b) hM)
        (Formula.replicate_yes ha _),
    fun bad _ hf => large_no (F := F.replicate (repeats β b)) (Nat.mul_pos (repeats_pos β b) hM)
      (Formula.replicate_bounded hb _) hβ (Formula.replicate_bad bad _) (repeats_large hM hβ b) hf⟩

end DSA.Hardness.Triples.GridPadding
