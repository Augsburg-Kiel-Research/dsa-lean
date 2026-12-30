/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveScoreMean

/-!
# Width tests for individual frames

At a genuine transition the summed score tests control the two
observations. The initial frame has no occupied cells. Frames after
a slot ceases to have a copy perform no draw. Both cases leave the
threshold unchanged, making the two tests automatic.
-/

@[expose] public section

namespace DSA.Parameters.Trial
open Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {d : ℕ}

theorem unchanged_next {a : Status D} {c : Status.Action D}
    (he : (a.act c).threshold = a.threshold) {u : Fin D} (hp : a.point = .available u) :
    a.next c = some u := by
  unfold Status.point at hp
  split at hp
  · rename_i h
    cases hp
    simp [Status.next,he,h.trans_lt a.index.isLt]
  · contradiction

theorem unchanged_hit {a : Status D} {c : Status.Action D}
    (he : (a.act c).threshold = a.threshold) : a.hit c = none := by
  unfold Status.hit
  cases h : a.point with
  | frozen i => rfl
  | available u =>
    have hh := a.index_le
    rw [h,Point.level] at hh
    simp only [unchanged_next he h,Option.elim_some]
    exact ite_eq_right (by omega)

theorem no_threshold_change (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ)
    (hc : d = 0 ∨ ¬T.hasCopy d t) (x : T.Atom y) :
    (((T.gridState y z t d).value x).act (T.action y d (T.schedule y z d t) x)).threshold =
      ((T.gridState y z t d).value x).threshold := by
  rcases hc with rfl | hn
  · rw [← gridState_act]
    change ((T.gridState y z t 1).value x).threshold = 0
    by_contra he
    obtain ⟨k,hk,P,_,_,hm⟩ := (T.threshold_raised y z t 1 x T.initialIndex).mp
      (Nat.pos_of_ne_zero he)
    have h₀ : k = 0 := by omega
    subst k
    exact no_first_cell ((T.selection y 0 P).coarse hm)
  · simp only [action,schedule,hn,ite_false,Status.act]

namespace Witness

variable (h : T.Witness y) (z : Coins ι D) (keep : Ranked ι → Bool)

theorem exposed_nonneg (t : ℚ) (d : ℕ) (u : Fin D) (v : Option (Fin D)) :
    0 ≤ (h.sampleAt z keep t d).exposure u v := by
  simp only [sampleAt,Measurement.sample]
  apply sum_nonneg
  intro x _
  split <;> first | exact ((T.mesh y).mass_pos x).le | exact le_rfl

theorem unchanged_widths (hc : d = 0 ∨ ¬T.hasCopy d t) :
    WidthTests (h.sampleAt z keep t d) (Scales.error (base D)) where
  virtual u v q hu hv := by
    have hz : (h.sampleAt z keep t d).passing u v q = 0 := by
      simp only [sampleAt,Measurement.sample,Point.passes]
      apply sum_eq_zero
      intro x _
      apply ite_eq_right
      rintro ⟨ha,hv',_⟩
      have hh := unchanged_next (T.no_threshold_change y z t hc x) ha
      obtain rfl : v = some u := hv'.symm.trans hh
      exact hu.not_ge hv
    rw [hz,zero_div]
    exact add_nonneg (div_nonneg (h.exposed_nonneg z keep t d u v) (weight_pos u).le)
      (by unfold Scales.error; positivity)
  old u v b := by
    have hz : (h.sampleAt z keep t d).oldIndex u v b = 0 := by
      simp only [sampleAt,Measurement.sample]
      apply sum_eq_zero
      intro x _
      apply ite_eq_right
      intro he
      have hn : none = some (u,v) :=
        (unchanged_hit (T.no_threshold_change y z t hc x)).symm.trans he
      contradiction
    rw [hz]
    exact add_nonneg (mul_nonneg (rate_pos _).le (h.exposed_nonneg z keep t d u v))
      (by unfold Scales.error; positivity)

theorem tested_widths (ht : t ∈ T.root.times) (hr : T.ReserveTests y z t)
    (hd : d+1 < stages D) (hc : T.hasCopy (d+1) t) :
    WidthTests (h.sampleAt z keep t (d+1)) (Scales.error (base D)) where
  virtual u v q hu _ := by
    have hh := hr.total (u,v,some q) hd hc
    rw [h.observed_virtual z d u v keep ht q,h.mean_eq z d _ keep t,indexProb_virtual v hu.le] at hh
    apply (div_le_div_of_nonneg_right hh (weight_pos q).le).trans
    rw [add_div,show (h.sampleAt z keep t (d+1)).exposure u v * (weight q / weight u) / weight q =
      (h.sampleAt z keep t (d+1)).exposure u v / weight u by
        have hq := weight_pos (K := ℚ) q
        have hu := weight_pos (K := ℚ) u
        field_simp]
    exact add_le_add le_rfl (div_le_self (by unfold Scales.error; positivity) (weight_ge_one q))
  old u v b := by
    have hh := hr.total (u,v,none) hd hc
    rw [h.observed_old z d u v keep ht b,h.mean_eq z d _ keep t,mul_comm] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (indexProb_old u v)
      (h.exposed_nonneg z keep t _ u v)) (div_le_self (by unfold Scales.error; positivity)
        (by simp)))

theorem frame_widths (ht : t ∈ T.root.times) (hr : T.ReserveTests y z t)
    (hd : d < stages D) :
    WidthTests (h.sampleAt z keep t d) (Scales.error (base D)) := by
  cases d with
  | zero => exact h.unchanged_widths z keep (Or.inl rfl)
  | succ d =>
    by_cases hc : T.hasCopy (d+1) t
    · exact h.tested_widths z keep ht hr hd hc
    · exact h.unchanged_widths z keep (Or.inr hc)

end Witness
end DSA.Parameters.Trial
