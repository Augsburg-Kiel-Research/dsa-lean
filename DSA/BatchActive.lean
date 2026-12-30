/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchPrefix

@[expose] public section

/-!
# Prefix discrepancy gives a simultaneous bound at every time

A batch has one destination for its entire lifetime. In a queue the
active batches are the difference of the started and ended prefixes.
-/
namespace DSA.Batch
open Finset

variable {ι κ : Type} [Fintype ι] [LinearOrder ι]
variable [Fintype κ] [DecidableEq κ]

def indicator (f : ι → κ) (d : κ) (i : ι) : ℝ := if f i = d then 1 else 0

def Ordered (Y : Instance ι) := Monotone Y.start ∧ Monotone Y.stop

theorem active_sum (Y : Instance ι) (t : ℚ) (w : ι → ℝ) :
    ∑ i ∈ Y.live t, w i =
    (∑ i ∈ univ.filter (fun i => Y.start i ≤ t), w i) -
    (∑ i ∈ univ.filter (fun i => Y.stop i ≤ t), w i) := by
  have hs : univ.filter (fun i => Y.stop i ≤ t) ⊆ univ.filter (fun i => Y.start i ≤ t) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(Y.valid i).le.trans (mem_filter.mp hi).2⟩
  rw [← sum_sdiff_eq_sub hs]
  apply sum_congr _ fun _ _ => rfl
  ext i
  simp [Instance.Active]

theorem active_round (Y : Instance ι) (ho : Ordered Y)
    (w : ι → κ → ℝ) (hn : ∀ i d, 0 ≤ w i d) (hu : ∀ i, ∑ d, w i d = 1) :
    ∃ f : ι → κ, (∀ i, 0 < w i (f i)) ∧ ∀ d t,
      |(∑ i ∈ Y.live t, indicator f d i) - ∑ i ∈ Y.live t, w i d| < 2 := by
  obtain ⟨f,hf,h⟩ := round_prefixes w hn hu
  refine ⟨f,hf,fun d t => ?_⟩
  have hp (v : ι → ℚ) (hv : Monotone v) :
      |(∑ i ∈ univ.filter (fun j => v j ≤ t), indicator f d i) -
        ∑ i ∈ univ.filter (fun j => v j ≤ t), w i d| < 1 := by
    have hc : Initial (univ.filter fun i => v i ≤ t) := by
      intro i hi j hj
      exact mem_filter.mpr ⟨mem_univ _,(hv hj.le).trans (mem_filter.mp hi).2⟩
    simp only [indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact h d _ hc
  rw [active_sum,active_sum]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hp _ ho.1)
  obtain ⟨h₃,h₄⟩ := abs_lt.mp (hp _ ho.2)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end DSA.Batch
