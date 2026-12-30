/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Envelope

@[expose] public section

/-!
# Home rows

The address of the bottom determines a unique candidate row. Discard a
request exactly when its envelope extends strictly beyond the upper cut.
At a given slot the discarded envelopes charge distinct cuts.
-/

namespace DSA.Parameters.Trial
open Address Reserve.Scales Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ} {T : Trial X D H}
  {y : ι → ℚ} {i j : ι} {t : ℚ} {q r : Ranked ι}

theorem ranked_valid (hq : q ∈ T.rankedAt T.root t) :
    Ranked.Valid T.envelopes (markSize D) (error D) T.root (stages D) q ∧
    q.Active T.envelopes t := by
  classical
  exact ⟨Ranked.mem_family.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩

theorem Witness.disjoint (h : T.Witness y) (hq : q ∈ T.rankedAt T.root t)
    (hr : r ∈ T.rankedAt T.root t) (hne : q ≠ r) :
    y q.label + T.envelopes.height q.label ≤ y r.label ∨
      y r.label + T.envelopes.height r.label ≤ y q.label := by
  obtain ⟨hq',ht⟩ := ranked_valid hq
  obtain ⟨hr',ht'⟩ := ranked_valid hr
  have he : q.label ≠ r.label := fun e => hne (hq'.unique hr' T.root_starts ht ht' e)
  exact h.sep _ _ he (X.meet_of_active (ranked_label hq).2 (ranked_label hr).2)

def rowNum (D : ℕ) (u : ℚ) : ℕ := ⌊u * rows (base D)⌋₊
def low (D r : ℕ) : ℚ := (r : ℚ) / rows (base D)
def high (D r : ℕ) : ℚ := ((r : ℚ)+1) / rows (base D)
def straddles (T : Trial X D H) (y : ι → ℚ) (i : ι) : Prop :=
  high D (rowNum D (y i)) < y i + T.envelopes.height i

set_option exponentiation.threshold 512 in
theorem rows_pos (hd : 1024 ≤ D) : 0 < rows (base D) := by
  unfold rows
  exact Nat.pow_pos (n := 400) (base_pos hd)

theorem Witness.row (h : T.Witness y) (i : ι) :
    rowNum D (y i) < rows (base D) ∧ low D (rowNum D (y i)) ≤ y i ∧
      y i < high D (rowNum D (y i)) := by
  have hp := rows_pos T.large
  have hr : (0 : ℚ) < rows (base D) := by exact_mod_cast hp
  have hu : y i < 1 := lt_of_lt_of_le (lt_add_of_pos_right _ (T.envelopes.pos i)) (h.top i)
  have he := Nat.floor_le (mul_nonneg (h.bottom i) hr.le)
  refine ⟨?_,(div_le_iff₀ hr).mpr he,(lt_div_iff₀ hr).mpr (Nat.lt_floor_add_one _)⟩
  have hh : y i * rows (base D) < (rows (base D) : ℚ) :=
    mul_lt_of_lt_one_left hr hu
  exact_mod_cast he.trans_lt hh

theorem Witness.distinct (h : T.Witness y) (hq : q ∈ T.rankedAt T.root t)
    (hr : r ∈ T.rankedAt T.root t) (h₁ : T.straddles y q.label)
    (h₂ : T.straddles y r.label) (he : rowNum D (y q.label) = rowNum D (y r.label)) :
    q = r := by
  by_contra hn
  have hq' := (h.row q.label).2.2
  have hr' := (h.row r.label).2.2
  unfold straddles at h₁ h₂
  rw [he] at h₁ hq'
  rcases h.disjoint hq hr hn with hl | hl <;> linarith

theorem Witness.straddling_loss (h : T.Witness y)
    (Q : Finset (Ranked ι)) (hq : Q ⊆ T.rankedAt T.root t)
    (hc : ∀ q ∈ Q, T.straddles y q.label) :
    ∑ q ∈ Q, T.rounded.height q.label ≤ error D := by
  have hinj : Q.card ≤ rows (base D) := by
    refine le_trans (card_le_card_of_injOn (fun q : Ranked ι => rowNum D (y q.label))
      (t := range (rows (base D))) ?_ ?_) (card_range _).le
    · exact fun q _ => mem_range.mpr (h.row _).1
    · exact fun q hm r hn => h.distinct (hq hm) (hq hn) (hc q hm) (hc r hn)
  have hs := base_pos T.large
  have h1 : (1:ℚ) ≤ base D := by exact_mod_cast hs
  have hp : (0:ℚ) < base D := by exact_mod_cast hs
  have le : ∀ q ∈ Q, T.rounded.height q.label ≤ band (base D) 0 :=
    fun q hm => ((T.flexible _).mp (ranked_label (hq hm)).1).le
  apply (sum_le_sum le).trans
  rw [sum_const,nsmul_eq_mul,coarse_eq hs]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hinj :
    (Q.card : ℚ) ≤ rows (base D)) (by positivity)).trans
  rw [rows,Nat.cast_pow,error]
  field_simp
  exact one_le_pow₀ h1

theorem Witness.band_load (h : T.Witness y) (Q : Finset (Ranked ι))
    (hq : Q ⊆ T.rankedAt T.root t) {l u : ℚ} (hl : l ≤ u)
    (lo : ∀ q ∈ Q, l ≤ y q.label)
    (hi : ∀ q ∈ Q, y q.label + T.envelopes.height q.label ≤ u) :
    ∑ q ∈ Q, T.envelopes.height q.label ≤ u - l := by
  classical
  induction Q using Finset.strongInductionOn generalizing u with
  | _ Q ih =>
    by_cases hn : Q.Nonempty
    · obtain ⟨q,hq',hmax⟩ := exists_max_image Q (fun q => y q.label) hn
      rw [← sum_erase_add _ _ hq']
      have hs := ih (Q.erase q) (erase_ssubset hq') ((erase_subset _ _).trans hq)
        (lo q hq') (fun r hr => lo r (mem_of_mem_erase hr))
      have below (r : Ranked ι) (hr : r ∈ Q.erase q) :
          y r.label + T.envelopes.height r.label ≤ y q.label := by
        obtain ⟨hne,hr⟩ := mem_erase.mp hr
        exact (h.disjoint (hq hr) (hq hq') hne).resolve_right
          (not_le.mpr ((hmax r hr).trans_lt (lt_add_of_pos_right _ (T.envelopes.pos _))))
      linarith [hs below, hi q hq']
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      exact sub_nonneg.mpr hl

theorem Witness.row_load (h : T.Witness y) (Q : Finset (Ranked ι))
    (hq : Q ⊆ T.rankedAt T.root t) {r : ℕ}
    (row : ∀ q ∈ Q, rowNum D (y q.label) = r)
    (fits : ∀ q ∈ Q, ¬T.straddles y q.label) :
    ∑ q ∈ Q, T.envelopes.height q.label ≤ 1 / (base D : ℚ)^400 := by
  have he : high D r - low D r = 1 / (base D : ℚ)^400 := by
    rw [high,low,← sub_div,add_sub_cancel_left,rows,Nat.cast_pow]
  rw [← he]
  exact h.band_load Q hq (by rw [← sub_nonneg,he]; positivity)
    (fun q hm => by rw [← row q hm]; exact (h.row _).2.1)
    (fun q hm => by rw [← row q hm]; exact le_of_not_gt (fits q hm))

end DSA.Parameters.Trial
