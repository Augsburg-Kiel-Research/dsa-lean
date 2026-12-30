/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxLayout

@[expose] public section

/-!
# Tiny requests with destination availability

The same boxes and internal packing work simultaneously for all destination
families admitting one always-available overflow destination. Both the
cardinality and the pointwise total-load guarantee are independent of
the number of destinations.
-/

namespace DSA.Box

open Finset Availability

variable {ι γ : Type} {X : Instance ι} {τ : ℚ} {J S : Finset ι}

structure Compressed (X : Instance ι) (τ : ℚ) (J : Finset ι) {γ : Type}
    [Fintype γ] (Y : Instance γ) : Prop where
  count : Fintype.card γ ≤ J.card
  height : ∀ i, Y.height i = τ^18
  layout : Nonempty (Layout X τ J Y)
  spans : ∀ b, ∃ U ⊆ J, ∀ t, Y.Active b t ↔ ∃ i ∈ U, X.Active i t
  total : ∀ t, Y.load t ≤ (∑ i ∈ here X J t, X.height i) + 6*τ
  transfer : ∀ {δ : Type} [Fintype δ] [DecidableEq δ] {L : δ → ℚ → Prop}
    {a : ι → δ → ℚ} {o : δ}, Allocation X L a → (∀ t, L o t) →
    ∃ b, Allocation Y L b ∧ ∀ d t, load Y (fun g => b g d) t ≤
      (∑ i ∈ here X J t, a i d) + 10*(Fintype.card δ : ℚ)*τ

theorem split_load [DecidableEq ι] (X : Instance ι) (h : S ⊆ J) (w : ι → ℚ) (t : ℚ) :
    (∑ i ∈ here X (J \ S) t, w i) + (∑ i ∈ here X S t, w i) = ∑ i ∈ here X J t, w i := by
  have he : here X (J \ S) t = here X J t \ here X S t := by
    ext i
    simp [here]
    tauto
  rw [he,sum_sdiff (here_mono h _)]

namespace Compressed

variable [Fintype γ] {Y : Instance γ} (c : Compressed X τ J Y)

include c in
theorem starts (b : γ) : ∃ i ∈ J, Y.start b = X.start i := by
  obtain ⟨U,hu,h⟩ := c.spans b
  obtain ⟨i,hi,ha⟩ := (h _).mp (Y.active_start b)
  exact ⟨i,hu hi,le_antisymm ((h _).mpr ⟨i,hi,X.active_start i⟩).1 ha.1⟩

include c in
theorem stops (b : γ) : ∃ i ∈ J, Y.stop b = X.stop i := by
  obtain ⟨U,hu,h⟩ := c.spans b
  obtain ⟨i,hi,_⟩ := (h _).mp (Y.active_start b)
  obtain ⟨j,hj,hmax⟩ := exists_max_image U X.stop ⟨i,hi⟩
  have ha := (h _).mpr ⟨j,hj,X.active_start j⟩
  refine ⟨j,hu hj,le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · intro hn
    obtain ⟨k,hk,hk'⟩ := (h _).mp ⟨ha.1.trans (X.valid j).le,hn⟩
    exact (hmax k hk).not_gt hk'.2
  · intro hn
    exact (lt_irrefl _) ((h (Y.stop b)).mpr ⟨j,hj,ha.2.le,hn⟩).2

theorem transfer_all [Fintype ι] (hc : Compressed X τ univ Y) {δ : Type}
    [Fintype δ] [DecidableEq δ] {L : δ → ℚ → Prop} {a : ι → δ → ℚ} {o : δ}
    (ha : Allocation X L a) (ho : ∀ t, L o t) :
    ∃ b, Allocation Y L b ∧ ∀ d t, load Y (fun g => b g d) t ≤
      load X (fun i => a i d) t + 10*(Fintype.card δ : ℚ)*τ := by
  simpa only [here,sum_filter,load] using hc.transfer ha ho

end Compressed

variable [Fintype ι]

theorem Compressed.peak_le [Fintype γ] {Y : Instance γ} (c : Compressed X τ J Y)
    (hpeak : X.peak ≤ 1) : Y.peak ≤ 1 + 6*τ :=
  Y.peak_le (fun t => (c.total t).trans (add_le_add_left ((Ordinary.here_le X J t).trans hpeak) _))

theorem compress (ht : 0 < τ) (h1 : τ ≤ 1/1000) (hpeak : X.peak ≤ 1)
    (hh : ∀ i ∈ J, X.height i ≤ τ^40) :
    ∃ (γ : Type) (_ : Fintype γ) (Y : Instance γ), Compressed X τ J Y := by
  classical
  have ht1 : τ ≤ 1 := by linarith
  have hτ : τ^3 ≤ τ/1000 := by
    apply le_trans (pow_le_pow_of_le_one ht.le ht1 (show 2 ≤ 3 by decide))
    nlinarith
  obtain ⟨S,hS,r,n,hf⟩ := Auxiliary.weighted ht h1 hpeak hh
  obtain ⟨G,hG⟩ := Ordinary.families ht ht1 hpeak hS hh
  obtain ⟨P⟩ := hG.plan ht hh
  let Y := P.boxes ht
  let Z := Auxiliary.intervals X S r ht
  refine ⟨P.Label ⊕ Auxiliary.Label X S r, inferInstance, combine Y Z, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [Fintype.card_sum]
    have hc : Fintype.card (Auxiliary.Label X S r) ≤ S.card := by
      unfold Auxiliary.Label
      rw [Fintype.card_coe]
      exact Auxiliary.components_count X S r
    exact (Nat.add_le_add P.count hc).trans (card_sdiff_add_card_eq_card hS.subset).le
  · rintro (i|i) <;> rfl
  · obtain ⟨l⟩ := ordinary_layout P ht ht1
    obtain ⟨v⟩ := Auxiliary.auxiliary_layout hf ht h1 (fun i hi => hh _ (hS.subset hi))
    exact ⟨l.join v⟩
  · rintro (C|C)
    · exact ⟨C.1.val,fun _ hi => (mem_sdiff.mp (P.family.mem C.1.property hi)).1,
        P.active ht C.1⟩
    · exact ⟨C.val,fun _ hi => hS.subset (Auxiliary.component_of C.property hi).1,
        Auxiliary.active_iff ht C⟩
  · intro t
    rw [combine_total]
    apply (add_le_add (P.total ht hpeak t) (Auxiliary.aux_total hf ht t)).trans
    rw [← split_load X hS.subset X.height t]
    linarith
  · intro δ _ _ L a o ha ho
    obtain ⟨b,hb,hb'⟩ := P.transfer ht hpeak ha ho
    obtain ⟨d,hd,hd'⟩ := Auxiliary.aux_transfer hf ht ha ho
    refine ⟨Sum.elim b d,combine_alloc hb hd,fun z t => ?_⟩
    rw [combine_load]
    have hd'' := hd' z t
    rw [Instance.live,Finset.sum_filter] at hd''
    apply (add_le_add (hb' z t) hd'').trans
    rw [← split_load X hS.subset (fun i => a i z) t]
    have hm : (1 : ℚ) ≤ Fintype.card δ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨o⟩
    have hmτ := mul_le_mul_of_nonneg_right hm ht.le
    have hm3 := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg (α := ℚ) (Fintype.card δ))
    split <;> linarith

end DSA.Box
