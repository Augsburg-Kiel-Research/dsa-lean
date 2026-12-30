/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridQueryPalette
public import DSA.Hardness.GridGap
public import DSA.Hardness.Transfer
public import DSA.Hardness.SourceSAT

@[expose] public section

/-!
# The gap on the printed list

The integer heights and peak are determined before any answer to the
separating test. Both implications of the promise concern the decoded
list, so they also apply to any reader that preserves the list order.
-/

namespace DSA.Hardness.Wire.GridProgram
open Triples GridPadding

structure PrintedGap (s : List Job) (H : Finset ℕ) (K : ℕ) (γ : ℝ) (Y : Prop) : Prop where
  proper : Proper s
  palette_eq : palette s = H
  low : 2 ≤ K
  peak : (read s proper).peak = K
  positive : 0 < γ
  accept : Y → (read s proper).Feasible K
  reject : ¬Y → ∀ T, (read s proper).Feasible T →
    (1+γ/(Real.log K/Real.log 2))*K ≤ T

variable {s : List Job} {H : Finset ℕ} {K C : ℕ} {γ : ℝ} {Y : Prop}

theorem printed {I : Type} [Fintype I] {P : Prefix I} {yes no : Prop}
    (p : Prints (job P) s) (hH : P.heights = H) (hk : 2 ≤ K) (hg : 0 < γ)
    (gap : Gap P K γ yes no)
    (hy : Y → yes) (hn : ¬Y → no) :
    PrintedGap s H K γ Y where
  proper := p.proper
  palette_eq := p.palette.trans hH
  low := hk
  peak := (p.peak p.proper).trans gap.peak
  positive := hg
  accept h := (p.feasible p.proper _).mpr (by obtain ⟨y,hp⟩ := gap.accept (hy h); exact ⟨_,hp⟩)
  reject h T fit := gap.reject (hn h) T ((p.feasible p.proper _).mp fit)

theorem PrintedGap.separates_at {D : Finset ℕ → Prop} {A : Set Query} {d : ℕ}
    (g : PrintedGap s H K γ Y) (hH : D H) (hd : 0 < d)
    (cmp : 1/(d : ℝ) < γ/(Real.log K/Real.log 2)) (sep : SeparatesOn D A) :
    Y ↔ (d,K,s) ∈ A := by
  have valid : Restricted D (d,K,s) :=
    ⟨g.proper,hd,g.peak,g.palette_eq.symm ▸ hH⟩
  have pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by have := g.low; omega)
  constructor
  · intro yes
    exact (sep _ valid).1 (g.accept yes)
  · intro acc
    by_contra no
    have le := g.reject no _ ((sep _ valid).2 acc)
    exact (not_lt_of_ge le) (mul_lt_mul_of_pos_right (add_lt_add_right cmp 1) pos)

theorem PrintedGap.separates {D : Finset ℕ → Prop} {A : Set Query}
    (g : PrintedGap s H K γ Y) (hH : D H) (hc : 1 < C)
    (enough : 1 < C*γ) (sep : SeparatesOn D A) :
    Y ↔ (C*Nat.clog 2 K,K,s) ∈ A := by
  let d := C*Nat.clog 2 K
  have hd : 0 < d := (exponent_bounds g.low (by omega : 0 < C)).1
  have cmp := (separation (A := 1) (c := γ) g.low g.low (by simp) hc (by simpa using enough)).2
  exact g.separates_at hH hd cmp sep

private theorem small_low {M : ℕ} (hm : 0 < M) : 2 ≤ smallPeak M :=
  (show 2 ≤ 3528 by decide).trans
    ((Nat.le_mul_of_pos_right 3528 hm).trans (small_peak_bounds hm).1)

private theorem large_low {M : ℕ} (hm : 0 < M) : 2 ≤ largePeak M :=
  (show 2 ≤ 35280 by decide).trans ((Nat.le_mul_of_pos_right 35280 hm).trans
    ((Nat.le_mul_of_pos_right (35280*M) (scale hm).bits_pos).trans (large_peak_bounds hm).1))

private theorem small_from_jobs {M V : ℕ} {F : Formula M V} {yes no : Prop}
    (hM : 0 < M) (p : Prints (job (smallOutput F hM)) s)
    (hk : 2 ≤ smallPeak M) (hg : 0 < γ)
    (gap : Gap (smallOutput F hM) (smallPeak M) γ yes no)
    (hy : Y → yes) (hn : ¬Y → no) :
    PrintedGap s (smallSet (side M)) (smallPeak M) γ Y :=
  printed p (small_heights F hM) hk hg gap hy hn

private theorem large_from_jobs {M V : ℕ} {F : Formula M V} {yes no : Prop}
    (hM : 0 < M) (p : Prints (job (largeOutput F hM)) s)
    (hk : 2 ≤ largePeak M) (hg : 0 < γ)
    (gap : Gap (largeOutput F hM) (largePeak M) γ yes no)
    (hy : Y → yes) (hn : ¬Y → no) :
    PrintedGap s (largeSet (side M) (bits M)) (largePeak M) γ Y :=
  printed p (large_heights F hM) hk hg gap hy hn

section
variable {M V b : ℕ} {β : ℝ} {F : Formula M V} {u : FormulaTable}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (p : Represents u (F.replicate (repeats β b)))
include hM hb hβ hy hn p

theorem small_formula :
    let m := repeats β b*M
    PrintedGap (small m u) (smallSet (side m)) (smallPeak m)
      (fraction β 126 b/10752) Y :=
  small_from_jobs (F := F.replicate (repeats β b)) (Nat.mul_pos (repeats_pos β b) hM)
    (small_correct p (Nat.mul_pos (repeats_pos β b) hM))
    (small_low (Nat.mul_pos (repeats_pos β b) hM))
    (div_pos (fraction_pos hβ (by decide : 0 < 126) b) (by positivity))
    (small_result hM hb hβ) hy hn

theorem large_formula :
    let m := repeats β b*M
    PrintedGap (large m u) (largeSet (side m) (bits m)) (largePeak m)
      (fraction β 126 b/73920) Y :=
  large_from_jobs (F := F.replicate (repeats β b)) (Nat.mul_pos (repeats_pos β b) hM)
    (large_correct p (Nat.mul_pos (repeats_pos β b) hM))
    (large_low (Nat.mul_pos (repeats_pos β b) hM))
    (div_pos (fraction_pos hβ (by decide : 0 < 126) b) (by positivity))
    (large_result hM hb hβ) hy hn

end
end DSA.Hardness.Wire.GridProgram
