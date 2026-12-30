/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchLoad

@[expose] public section

/-!
# Redirecting unsupported batch portions to overflow

An option type represents the rectangles and one overflow destination.
For a rectangle we retain the original amounts precisely when its
window covers the whole hull. The remaining height goes to overflow.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι β ρ : Type} [Fintype ρ]

structure Portions (X : Instance ι) (S : Finset ι) (J : ρ → Window)
    (w : ι → Option ρ → ℝ) : Prop where
  nonneg : ∀ i ∈ S, ∀ r, 0 ≤ w i r
  sum : ∀ i ∈ S, ∑ r, w i r = X.height i
  allowed : ∀ i ∈ S, ∀ r, 0 < w i (some r) → Contains (J r) X i

noncomputable def kept (Y : Instance β) (m : β → Finset ι) (J : ρ → Window)
    (w : ι → Option ρ → ℝ) (b : β) (r : ρ) :=
  if Contains (J r) Y b then ∑ i ∈ m b, w i (some r) else 0

noncomputable def send (Y : Instance β) (m : β → Finset ι) (J : ρ → Window)
    (w : ι → Option ρ → ℝ) (v : ℝ) (b : β) : Option ρ → ℝ
  | none => v - ∑ r, kept Y m J w b r
  | some r => kept Y m J w b r

variable [LinearOrder β] [Fintype β]
variable {X : Instance ι} {Y : Instance β} {m : β → Finset ι} {J : ρ → Window}
    {S : Finset ι} {v : ℝ} {w : ι → Option ρ → ℝ}

omit [LinearOrder β] [Fintype β] in
theorem send_sum (b : β) : ∑ r, send Y m J w v b r = v := by
  rw [Fintype.sum_option]
  simp only [send]
  abel

namespace Line
variable (h : Line X Y m S v) (hw : Portions X S J w)
include h hw

theorem weight (b : β) : ∑ d, ∑ i ∈ m b, w i d = total X (m b) := by
  rw [sum_comm]
  exact sum_congr rfl fun i hi => hw.sum i (h.sub _ hi)

theorem kept_le (b : β) (r : ρ) :
    kept Y m J w b r ≤ ∑ i ∈ m b, w i (some r) := by
  unfold kept
  split
  · exact le_rfl
  · exact sum_nonneg fun i hi => hw.nonneg i (h.sub _ hi) _

theorem mass_le (b : β) (d : Option ρ) : ∑ i ∈ m b, w i d ≤ v :=
  (single_le_sum (f := fun z => ∑ i ∈ m b, w i z)
    (fun _ _ => sum_nonneg fun i hi => hw.nonneg i (h.sub _ hi) _) (mem_univ d)).trans
      ((h.weight hw b).le.trans (h.bound b))

theorem send_nonneg (b : β) (d : Option ρ) : 0 ≤ send Y m J w v b d := by
  cases d with
  | some r =>
    rw [send,kept]
    split
    · exact sum_nonneg fun i hi => hw.nonneg i (h.sub _ hi) _
    · exact le_rfl
  | none =>
    rw [send]
    apply sub_nonneg.mpr
    apply (sum_le_sum (s := univ) (fun r _ => h.kept_le hw b r)).trans
    have H := (h.weight hw b).le.trans (h.bound b)
    rw [Fintype.sum_option] at H
    exact (le_add_of_nonneg_left (sum_nonneg fun i hi =>
      hw.nonneg i (h.sub _ hi) none)).trans H

theorem send_le (b : β) (d : Option ρ) : send Y m J w v b d ≤ v :=
  (single_le_sum (fun r _ => h.send_nonneg hw b r) (mem_univ d)).trans_eq (send_sum _)

theorem rectangle (r : ρ) (t : ℚ) :
    ∑ b ∈ Y.live t, send Y m J w v b (some r) ≤
      (∑ i ∈ active X S t, w i (some r)) + 3*v := by
  have ha := h.compare t (fun i => w i (some r)) (fun b => send Y m J w v b (some r))
    (fun _ => 0) (fun i hi => hw.nonneg i hi _) (fun _ => le_rfl)
    (fun b => h.send_le hw b _) (fun b _ _ => by rw [add_zero]; exact h.kept_le hw b r)
  simpa using ha

end Line
end DSA.Batch
