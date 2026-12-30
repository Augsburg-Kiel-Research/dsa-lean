/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveImposedClass

/-!
# Total height in imposed bands

At a fixed level the earlier maximal gaps are taken at the common
comparison slot. Thus they can be counted over all freezing steps
together. Requests whose entire core is exceptional are charged twice
the exceptional width. All other requests meet a long gap end.
-/

@[expose] public section

namespace DSA.Parameters.Trial.Witness

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} (h : T.Witness y) (z : Coins ι D)

theorem core_loss (i : Fin D) (Q : Finset (Ranked ι))
    (hq : Q ⊆ h.remaining z t) (ha : ∀ q ∈ Q, T.ImposedAt y z t q i)
    (hc : ∀ q ∈ Q, T.wholePart y i q ⊆ T.uncertain y t i) :
    (∑ q ∈ Q, T.rounded.height q.label) ≤
      2 * Demand.width (T.mesh y).mass (T.uncertain y t i) := by
  have hd : Set.PairwiseDisjoint (↑Q) (T.wholePart y i) := by
    intro q hq' r hr hne
    exact Disjoint.mono (T.whole_subset y i q) (T.whole_subset y i r)
      (h.ranked_apart (remaining_active (hq hq')) (remaining_active (hq hr)) hne)
  have hs : Q.biUnion (T.wholePart y i) ⊆ T.uncertain y t i := by
    intro x hx
    obtain ⟨q,hq',hx⟩ := mem_biUnion.mp hx
    exact hc q hq' hx
  apply (sum_le_sum (s := Q) fun q hq => ((ha q hq).whole_width h).2).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [Demand.width,← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => ((T.mesh y).mass_pos x).le)

theorem end_loss (i : Fin D) (Q : Finset (Ranked ι))
    (hq : Q ⊆ h.remaining z t) (ha : ∀ q ∈ Q, T.ImposedAt y z t q i)
    (hc : ∀ q ∈ Q, T.reachesEnd y t i q) :
    (∑ q ∈ Q, T.rounded.height q.label) ≤ (stages D : ℚ) * (12 / (base D : ℚ)^6) := by
  classical
  have hp := Address.base_pos T.large
  have hs : (1 : ℚ) ≤ base D := by exact_mod_cast (show 1 ≤ base D from hp)
  have hw := Scales.w_pos hp (i.val+1)
  have hband : Scales.w (base D) (i.val+1) ≤ Scales.band (base D) (i.val+1) :=
    le_mul_of_one_le_left hw.le (by linarith : (1 : ℚ) ≤ 2*base D)
  have hb := hw.le.trans hband
  let E : Demand.Envelopes (T.mesh y).mass (Scales.band (base D) (i.val+1)) (Ranked ι) := {
    jobs := Q
    env := fun q => T.strip y q.label
    height := fun q => T.rounded.height q.label
    convex := fun q _ => T.strip_interval y q.label
    disjoint := fun _ h₁ _ h₂ hne => h.ranked_apart (remaining_active (hq h₁))
      (remaining_active (hq h₂)) hne
    nonneg := fun q _ => (T.rounded.pos q.label).le
    fit := fun _ _ => h.size_le _
    small := fun q hq => (ha q hq).2.1.le.trans (le_mul_of_one_le_left hb (by norm_num))
  }
  have ho := E.classified_loss (i.val+1) (fun x => ((T.mesh y).mass_pos x).le)
    (T.mesh y).total.le hb
    (fun d : Fin (stages D) => T.region y d.val {t})
    (fun d => T.longGaps y d.val t i) ∅
    (fun d x => (T.level_width y (i.val+1) (by omega) d.val {t} x).le.trans hband)
    (fun _ _ hg => (mem_filter.mp hg).2.1) (Scales.upper_pos hp i.val)
    (fun _ _ hg => (mem_filter.mp hg).2.2.le) (fun q hq => Or.inr (hc q hq))
  rw [Fintype.card_fin,Scales.imposed_ratio hp,Demand.width,sum_empty,zero_add] at ho
  exact ho

theorem level_imposed_loss (i : Fin D) (Q : Finset (Ranked ι))
    (hq : Q ⊆ h.remaining z t) (ha : ∀ q ∈ Q, T.ImposedAt y z t q i) :
    (∑ q ∈ Q, T.rounded.height q.label) ≤ (stages D : ℚ) *
      ((1+80*(base D : ℚ)^56) * (1/(base D : ℚ)^120) + 24/(base D : ℚ)^42 +
        12/(base D : ℚ)^6) := by
  classical
  let C := Q.filter fun q => T.wholePart y i q ⊆ T.uncertain y t i
  have hs : C ⊆ Q := filter_subset _ _
  have hl : Q \ C ⊆ Q := sdiff_subset
  have hc := (h.core_loss z i C (hs.trans hq) (fun q hq => ha q (hs hq))
    (fun _ hm => (mem_filter.mp hm).2)).trans
      (mul_le_mul_of_nonneg_left (T.uncertain_width y t i) (by norm_num : (0 : ℚ) ≤ 2))
  have he := h.end_loss z i (Q \ C) (hl.trans hq) (fun q hq => ha q (hl hq)) (by
    intro q hm
    exact ((ha q (hl hm)).classification h (hq (hl hm))).resolve_left
      (fun he => (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨hl hm,he⟩)))
  rw [← sum_sdiff hs,add_comm]
  apply (add_le_add hc he).trans
  rw [mul_add (stages D : ℚ) _ (12 / _),mul_left_comm]
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : (1 : ℚ) ≤ base D :=
    by exact_mod_cast (show 1 ≤ base D from Address.base_pos T.large)
  have hl : (1 : ℚ) ≤ (base D : ℚ)^56 := one_le_pow₀ hs
  rw [mul_add,← mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Charge all simultaneous requests in imposed bands, regardless of
which earlier step first froze the touching cell. -/
theorem imposed_loss (Q : Finset (Ranked ι)) (hq : Q ⊆ h.remaining z t)
    (ha : ∀ q ∈ Q, T.Imposed y z t q) :
    (∑ q ∈ Q, T.rounded.height q.label) ≤ error D ^ 2 := by
  classical
  have hsum (q : Ranked ι) (hm : q ∈ Q) :
      T.rounded.height q.label ≤
        ∑ i, if T.ImposedAt y z t q i then T.rounded.height q.label else 0 := by
    obtain ⟨i,hi⟩ := ha q hm
    have hh := single_le_sum (s := univ)
      (f := fun i => if T.ImposedAt y z t q i then T.rounded.height q.label else 0)
      (fun _ _ => by split <;> first | exact (T.rounded.pos q.label).le | exact le_rfl) (mem_univ i)
    rwa [ite_eq_left hi] at hh
  apply (sum_le_sum hsum).trans
  rw [sum_comm]
  simp_rw [← sum_filter]
  apply (sum_le_sum (s := univ) (fun i _ => h.level_imposed_loss z i
    (Q.filter fun q => T.ImposedAt y z t q i) ((filter_subset _ _).trans hq)
    (fun _ hm => (mem_filter.mp hm).2))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm (D : ℚ)]
  have hb := base_large T.large
  have hd := T.large
  have hp : stages D ≤ base D := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))
  exact Demand.imposed_arithmetic (by exact_mod_cast (show 8 ≤ base D by omega)) (by positivity)
    (by exact_mod_cast hp) (by positivity) (by exact_mod_cast (show D ≤ base D by omega))

end DSA.Parameters.Trial.Witness
