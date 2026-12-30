/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSteps

@[expose] public section

/-!
# Rescaling one step to the local question

The chosen queue consists entirely of identical-height unit pairs.
The refinement map is a singleton on every other queue. The floor
1/R for those requests accounts for completed shorter queues.
-/

namespace DSA.Join
open Finset
open scoped Classical

structure Operation {ι τ κ : Type} [Fintype ι] (X : Instance ι) (Y : Instance τ)
    (f : ι → τ) (tag : τ → κ) (q : κ) (R : ℚ) : Prop where
  formed : Formed X Y f
  queues : Queue.Compatible Y tag
  before : Queue.Compatible X (tag ∘ f)
  bound : 1 ≤ R
  minimum : ∀ i, 1/R ≤ X.height i
  units : ∀ i, tag (f i) = q → X.height i = 1
  multiplicity : ∀ i, (fiber f i).card = if tag i = q then 2 else 1

namespace Copies

variable {ι κ : Type} [Fintype ι] {X : Instance ι} {tag : ι → κ}
    {init e g : κ → ℕ} {u T l : ℚ} {i : ι}

omit [Fintype ι] in
theorem each_pos (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) (i : ι) :
    0 < each X tag e i := div_pos (X.pos _) (by positivity)

def normalized (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) {x : ℚ} (hx : 0 < x) :=
  (refineBy X tag e).scale x⁻¹ (inv_pos.mpr hx)

theorem normalized_peak (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) {x : ℚ} (hx : 0 < x) :
    (normalized X tag e hx).peak = X.peak / x := by
  rw [normalized,Instance.scale_peak,(grouping X tag e).peak.symm,div_eq_inv_mul]

theorem normalized_opt (X : Instance ι) (tag : ι → κ) (e : κ → ℕ) {x : ℚ} (hx : 0 < x) :
    opt (normalized X tag e hx) = opt (refineBy X tag e) / x := by
  rw [normalized,scaled_opt,Rat.cast_inv,div_eq_inv_mul]

theorem Plan.operation (h : Plan X tag init u T l) (he : e ≤ init)
    (hs : Next X tag e g i) :
    Operation (normalized X tag e (each_pos X tag e i))
      (normalized X tag g (each_pos X tag e i)) (hs.1.parent tag) (label tag g) (tag i) (T/u) := by
  have hx := each_pos X tag e i
  have ht := h.positive.trans_le h.ratio
  have hc := h.compatible
  refine ⟨(hs.1.formed X tag).scale (inv_pos.mpr hx),?_,?_,
    (one_le_div h.positive).mpr h.ratio,?_,?_,?_⟩
  · intro j k hq
    obtain ⟨hh,hg⟩ := Copies.compatible hc g j k hq
    exact ⟨congrArg (fun z => (each X tag e i)⁻¹*z) hh,hg⟩
  · intro j k hq
    obtain ⟨hh,hg⟩ := Copies.compatible hc e j k hq
    exact ⟨by rw [normalized,Instance.scale_height,Instance.scale_height,hh],hg⟩
  · intro j
    change 1/(T/u) ≤ (each X tag e i)⁻¹ * each X tag e j.1
    rw [one_div,inv_div,← div_eq_inv_mul,div_le_div_iff₀ ht hx,mul_comm u]
    exact (h.scale_range he hs).2.2 _
  · intro j hj
    have hu := uniform hc e (i := j.1) (j := i) hj
    change (each X tag e i)⁻¹ * each X tag e j.1 = 1
    rw [hu,inv_mul_cancel₀ hx.ne']
  · exact hs.1.fiber_size tag

theorem Plan.peak_range (h : Plan X tag init u T l) (he : e ≤ init)
    (hs : Next X tag e g i) :
    1/T ≤ (normalized X tag e (each_pos X tag e i)).peak ∧
    (normalized X tag e (each_pos X tag e i)).peak ≤ 4/l := by
  rw [normalized_peak]
  obtain ⟨hh,ht,_⟩ := h.scale_range he hs
  have hx := each_pos X tag e i
  refine ⟨(div_le_div_iff₀ (hx.trans_le ht) hx).mpr ?_,(div_le_div_iff₀ hx h.floor).mpr ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h.low (hx.le.trans ht)]
  · linarith [mul_le_mul_of_nonneg_right h.high h.floor.le]

end Copies
end DSA.Join
