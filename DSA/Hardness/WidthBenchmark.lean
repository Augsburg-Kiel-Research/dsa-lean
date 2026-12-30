/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WidthTransfer
public import DSA.Hardness.JoinBisection
public import DSA.BatchSearch

@[expose] public section

/-!
# Consecutive batches after normalization

Suppose restoring the original requests raises the optimum by a factor
of at least 1+20a above the common peak. If all restored heights fit
under the small-request cutoff, the normalized split instance has
benchmark strictly greater than 1+5a. The search theorem is applied to
the original requests, with their original queue labels.
-/

namespace DSA
open Join Join.Copies Finset

variable {ι κ : Type}

theorem Queue.Compatible.scale {X : Instance ι} {tag : ι → κ}
    (c : Queue.Compatible X tag) {q : ℚ} (hq : 0 < q) :
    Queue.Compatible (X.scale q hq) tag := by
  intro i j e
  exact ⟨congrArg (q * ·) (c i j e).1, (c i j e).2⟩

variable [Fintype ι] [Fintype κ]

theorem Batch.opt_le_benchmark (p : Batch.Params) (X : Instance ι) (tag : ι → κ)
    (ht : Queue.Compatible X tag) (labels : Fintype.card κ ≤ p.Q) (peak : X.peak ≤ 1) :
    opt X ≤ (1+5*(p.a:ℝ))*Batch.benchmark p X := by
  classical
  let xs := (univ : Finset ι).toList
  have all (i : ι) : i ∈ xs := by simp [xs]
  let R := Batch.Queues.make tag (Batch.compatible_of_all ht) labels xs (nodup_toList _) all
  obtain ⟨⟨A,y,_,fit,le⟩,_⟩ := R.search_spec all peak
  exact (opt_le (show X.Feasible A from ⟨_,fit⟩)).trans le

namespace Hardness.Joining.Halves

variable {X : Instance ι} {tag : ι → κ} {init : κ → ℕ} (h : Halves X tag init)
    (p : Batch.Params) {K : ℕ} (hK : 0 < K)

include h

omit [Fintype ι] in
theorem normalized_compatible :
    Queue.Compatible (normalized X tag init (Nat.cast_pos.mpr hK)) (label tag init) :=
  (Join.Copies.compatible h.compatible init).scale _

omit [Fintype ι] in
/-- Only the split queues use the height bound of four. -/
theorem limited (cut : 4/(K:ℚ) ≤ p.u) :
    Limited (normalized X tag init (Nat.cast_pos.mpr hK))
      (X.scale (K:ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hK))) Sigma.fst p.u := by
  intro i
  by_cases e : init (tag i.1) = 0
  · left
    simp [normalized,refineBy,each,e]
  · right
    rw [Instance.scale_height, ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (h.short i.1 (Nat.pos_of_ne_zero e))
      (Nat.cast_nonneg K)).trans cut

theorem benchmark_eq (cut : 4/(K:ℚ) ≤ p.u) :
    Batch.benchmark p (normalized X tag init (Nat.cast_pos.mpr hK)) =
      Batch.benchmark p (X.scale (K:ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hK))) :=
  ((grouping X tag init).scale (inv_pos.mpr (Nat.cast_pos.mpr hK))).benchmark_eq
    (h.limited p hK cut)

omit h [Fintype κ] in
theorem normalized_unit (peak : X.peak = K) (fit : opt (refineBy X tag init) ≤ K) :
    (normalized X tag init (Nat.cast_pos.mpr hK)).peak = 1 ∧
    opt (normalized X tag init (Nat.cast_pos.mpr hK)) = 1 := by
  have unit : (normalized X tag init (Nat.cast_pos.mpr hK)).peak = 1 := by
    rw [normalized_peak,peak,div_self (Nat.cast_pos.mpr hK : 0 < (K:ℚ)).ne']
  refine ⟨unit,le_antisymm ?_ ?_⟩
  · rw [normalized_opt,Rat.cast_natCast]
    exact (div_le_one (Nat.cast_pos.mpr hK)).mpr fit
  · simpa only [unit,Rat.cast_one] using peak_le_opt (normalized X tag init (Nat.cast_pos.mpr hK))

theorem width (peak : X.peak = K) (labels : Fintype.card κ ≤ p.Q)
    (gap : (1+20*(p.a:ℝ))*K ≤ opt X) (cut : 4/(K:ℚ) ≤ p.u) :
    1+5*(p.a:ℝ) < Batch.benchmark p (normalized X tag init (Nat.cast_pos.mpr hK)) := by
  let Y := X.scale (K:ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hK))
  have top : Y.peak = 1 := by
    unfold Y
    rw [Instance.scale_peak,peak,inv_mul_cancel₀ (Nat.cast_pos.mpr hK).ne']
  have large : 1+20*(p.a:ℝ) ≤ opt Y := by
    unfold Y
    rw [scaled_opt,Rat.cast_inv,Rat.cast_natCast,← div_eq_inv_mul]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hK)).mpr gap
  have upper := Batch.opt_le_benchmark p Y tag (h.compatible.scale _) labels top.le
  have pos : 0 < (p.a:ℝ) := Rat.cast_pos.mpr p.pos
  have lim : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  have strict : (1+5*(p.a:ℝ))*(1+5*p.a) < 1+20*p.a := by nlinarith
  rw [h.benchmark_eq p hK cut]
  exact lt_of_mul_lt_mul_left (strict.trans_le (large.trans upper)) (by positivity)

end Hardness.Joining.Halves
end DSA
