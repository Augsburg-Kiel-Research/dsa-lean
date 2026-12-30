/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchFlow

@[expose] public section

/-!
# Overflow depends only on the rectangles active at the slot

On a full batch whose members are all present, a positive redirection
requires a contained member and an uncovered hull. There are at most
two such batches per rectangle. No inactive rectangle contributes.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι β ρ : Type} [Fintype ρ] [LinearOrder β] [Fintype β]

noncomputable def present (J : ρ → Window) (t : ℚ) := univ.filter fun r => (J r).live t

noncomputable def charge (X : Instance ι) (Y : Instance β) (m : β → Finset ι)
    (J : ρ → Window) (v : ℝ) (t : ℚ) (b : β) :=
  ∑ r ∈ present J t, if b ∈ lost X Y m (J r) then v else 0

namespace Line
variable {X : Instance ι} {Y : Instance β} {m : β → Finset ι} {J : ρ → Window}
    {S : Finset ι} {v : ℝ} {w : ι → Option ρ → ℝ}
variable (h : Line X Y m S v) (hw : Portions X S J w)
include h

theorem charge_le (t : ℚ) :
    ∑ b ∈ Y.live t, charge X Y m J v t b ≤ (present J t).card * (2*v) := by
  unfold charge
  rw [sum_comm]
  apply (sum_le_card_nsmul _ _ (2*v) ?_).trans (by rw [nsmul_eq_mul])
  intro r _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ h.positive.le
  have hc : (Y.live t).filter (fun b => b ∈ lost X Y m (J r)) ⊆ lost X Y m (J r) :=
    fun _ hb => (mem_filter.mp hb).2
  exact_mod_cast (card_le_card hc).trans (h.lost_le _)

include hw

theorem loss_le (b : β) (t : ℚ) (ha : ∀ i ∈ m b, X.Active i t) (r : ρ) :
    (∑ i ∈ m b, w i (some r)) - kept Y m J w b r ≤
      if (J r).live t then (if b ∈ lost X Y m (J r) then v else 0) else 0 := by
  by_cases hc : Contains (J r) Y b
  · rw [kept,ite_eq_left hc,sub_self]
    have := h.positive.le
    split_ifs <;> first | exact this | exact le_rfl
  rw [kept,ite_eq_right hc,sub_zero]
  by_cases he : ∃ i ∈ m b, 0 < w i (some r)
  · obtain ⟨i,hi,hp⟩ := he
    have hh := hw.allowed i (h.sub b hi) r hp
    have hl : b ∈ lost X Y m (J r) := mem_filter.mpr ⟨mem_univ _,hc,i,hi,hh⟩
    rw [ite_eq_left (hh.live (ha i hi)),ite_eq_left hl]
    exact h.mass_le hw b _
  · have hn := sum_nonpos (s := m b) (f := fun i => w i (some r))
      (fun i hi => not_lt.mp fun hp => he ⟨i,hi,hp⟩)
    have hv := h.positive.le
    split_ifs <;> first | exact hn | exact hn.trans hv

theorem overflow (t : ℚ) :
    ∑ b ∈ Y.live t, send Y m J w v b none ≤
      (∑ i ∈ active X S t, w i none) + (3+2*(present J t).card)*v := by
  have hc (b : β) : 0 ≤ charge X Y m J v t b := by
    apply sum_nonneg
    intro r _
    split
    · exact h.positive.le
    · exact le_rfl
  have hg (b : β) (he : total X (m b) = v) (ha : ∀ i ∈ m b, X.Active i t) :
      send Y m J w v b none ≤ (∑ i ∈ m b, w i none) + charge X Y m J v t b := by
    have hl := sum_le_sum (s := univ) fun r _ => h.loss_le hw b t ha r
    rw [sum_sub_distrib,← sum_filter] at hl
    have heq := (h.weight hw b).trans he
    rw [Fintype.sum_option] at heq
    unfold charge present
    rw [send]
    linarith
  apply (h.compare t _ _ _ (fun i hi => hw.nonneg i hi none) hc (fun b => h.send_le hw b none) hg).trans
  linarith [h.charge_le (J := J) t]

end Line
end DSA.Batch
