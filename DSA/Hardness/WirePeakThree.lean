/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePeakPromise

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace PeakProblem
open Fixed ThreePadding

def threeHeights (_ : ℕ) (H : Finset ℕ) : Prop := H = {5,6,32}
noncomputable def sqrtCut (c : ℝ) (K : ℕ) : ℝ := K + c * Real.sqrt K

private theorem fixed_list {M V b : ℕ} {β : ℝ} {F : Formula M V}
    {Y : Prop} {s : List Job} (d : ℕ)
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (p : Prints (job (ThreePadding.output (F.replicate (repeats β b))
      (Nat.mul_pos (repeats_pos hβ b) hM))) s) :
    let K := ThreePadding.peak (repeats β b*M)
    Cases threeHeights (sqrtCut (fraction β 32 b / 2392)) Y (d,K,s) ∧
      K ≤ 1024*repeats β b*M := by
  intro K
  have r := three_heights hM hb hβ
  have low : 2 ≤ K := by
    have := rows_pos (Nat.mul_pos (repeats_pos hβ b) hM)
    unfold K ThreePadding.peak
    omega
  refine ⟨⟨p.proper,low,(p.peak p.proper).trans r.2.1,p.palette.trans r.1,?_,?_⟩,r.2.2.1⟩
  · intro y
    obtain ⟨_,fit⟩ := r.2.2.2.1 (hy y)
    exact (p.feasible p.proper _).mpr ⟨_,fit⟩
  · intro no H fit
    exact r.2.2.2.2 (hn no) H ((p.feasible p.proper H).mp fit)

private theorem fixed_table {M V b : ℕ} {β : ℝ} {F : Formula M V}
    {Y : Prop} {u : FormulaTable} (d : ℕ)
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (p : Represents u (F.replicate (repeats β b))) :
    let K := ThreePadding.peak (repeats β b*M)
    Cases threeHeights (sqrtCut (fraction β 32 b / 2392)) Y (d,K,three (repeats β b*M) u) ∧
      K ≤ 1024*repeats β b*M := by
  exact fixed_list d hM hb hβ hy hn (three_correct p (Nat.mul_pos (repeats_pos hβ b) hM))

theorem three_image {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) :
    ∃ c : ℝ, 0 < c ∧ ∀ φ : CNF ℕ,
      Cases threeHeights (sqrtCut c) φ.Satisfiable (threeQuery (threeCopies b) 1 (f φ)) ∧
      (threeQuery (threeCopies b) 1 (f φ)).2.1 ≤ 1024*threeCopies b*count (f φ) := by
  let n := threeCopies b
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have hc := fraction_pos hp (by decide : 0 < 32) incidence
  refine ⟨fraction (adjusted b) 32 incidence/2392,by positivity, ?_⟩
  intro φ
  have hM := (count_bounds (f φ)).1
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  have printed := (repeatedSource_represents (repeats (adjusted b) incidence) (f φ))
  have ok := fixed_table (1*side (n*count (f φ))) hM (occurrence (f φ)) hp v.2.2.2.1 v.2.2.2.2 printed
  dsimp only [threeQuery,threeSchedule,n,threeCopies]
  exact ok

theorem three_peak {f : CNF ℕ → CNF ℕ} {L p q : ℕ} {b : ℚ}
    (h : GapMap f L p b) (near : Near f q) :
    ∃ c : ℝ, 0 < c ∧ Reduction threeHeights (sqrtCut c) q := by
  obtain ⟨c,hc,g⟩ := three_image h
  exact ⟨c,hc,from_count near ((poly_threeQuery (threeCopies b) 1).comp h.time) g⟩

end PeakProblem
end DSA.Hardness.Wire
