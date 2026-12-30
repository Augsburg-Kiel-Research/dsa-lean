/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankedIntervals

@[expose] public section

/-!
# Rounding a transfer group

A group consists of all transfers with one common vector of proportions.
Use the maximum height in the group. For every destination used with
positive weight this maximum is small compared with the width there.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve.Scales

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {t : ℚ} {q : Ranked ι}

def scaleOf : Shared D → ℚ
  | none => 1
  | some c => cellWidth c

theorem scaleOf_pos (hd : 1024 ≤ D) (c : Shared D) : 0 < scaleOf c := by
  cases c with
  | none => exact zero_lt_one
  | some c => exact cell_pos hd c

theorem error_small (hd : 1024 ≤ D) : error D ≤ 1 := by
  rw [error,div_le_one (by have := base_pos hd; positivity)]
  exact_mod_cast base_pos hd

def slack (c : Shared D) := 136 * (β (base D) * scaleOf c) / error D

theorem slack_nonneg (hd : 1024 ≤ D) (c : Shared D) : 0 ≤ slack c := by
  have := scaleOf_pos hd c
  have := error_pos hd
  unfold slack β
  positivity

theorem slack_total (hd : 1024 ≤ D) (c : Shared D) :
    ((stages D * D : ℕ) : ℚ) * slack c ≤ error D * scaleOf c / 1000 := by
  have hs : 1 ≤ stages D := stages_pos hd
  have hm : D ≤ stages D := Nat.le_self_pow (by decide) D
  have hb : 136000 * (stages D * D) ≤ base D := calc
    _ ≤ 136000 * (stages D * stages D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = 136000 * stages D ^ 2 := by ring
    _ ≤ base D := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hs (by decide))
  have hs1 : (1 : ℚ) ≤ base D := by exact_mod_cast base_pos hd
  have he : (136000 : ℚ) * ↑(stages D * D : ℕ) ≤ (base D : ℚ)^13 := le_trans
    (by exact_mod_cast hb : (136000 : ℚ) * ↑(stages D * D : ℕ) ≤ base D)
    (le_self_pow₀ hs1 (by decide))
  have hc := scaleOf_pos hd c
  have hs0 : (0 : ℚ) < base D := by linarith
  unfold slack β error
  field_simp
  nlinarith

structure ValidWeights (T : Trial X D H) (q : Ranked ι) (w : Shared D → ℚ) : Prop where
  nonnegative : ∀ c, 0 ≤ w c
  unit : ∑ c, w c = 1
  small : ∀ c, 0 < w c → T.rounded.height q.label ≤ β (base D) * scaleOf c

theorem ValidWeights.legal {w : Shared D → ℚ} (h : T.ValidWeights q w)
    (hq : q ∈ T.ranks) {c : Shared D} (hp : 0 < w c) :
    Address.legal (T.rounded.height q.label) (.inl c) := by
  cases c with
  | none => exact (T.flexible _).mp (T.root_job hq)
  | some c => exact h.small _ hp

noncomputable def activePart (T : Trial X D H) (I : Finset (Ranked ι)) (t : ℚ) :
    Finset (Ranked ι) := by
  classical
  exact I.filter fun q => q ∈ T.rankedAt T.root t

theorem activePart_mem {I : Finset (Ranked ι)} :
    q ∈ T.activePart I t ↔ q ∈ I ∧ q ∈ T.rankedAt T.root t := by
  classical
  exact mem_filter

theorem demand_eq {I : Finset (Ranked ι)} (hI : I ⊆ T.ranks)
    (ht : t ∈ T.root.times) (f : Ranked ι → ℚ) :
    Sweep.demand T.rankedInstance I f (T.clock t) = ∑ q ∈ T.activePart I t, f q := by
  classical
  rw [Sweep.demand,activePart,sum_filter]
  exact sum_congr rfl fun q hq => by simp only [T.ranked_instance_iff (hI hq) ht]

theorem round_group {I : Finset (Ranked ι)} (hI : I ⊆ T.ranks) {w : Shared D → ℚ}
    (hw : ∀ q ∈ I, T.ValidWeights q w) :
    ∃ f : Ranked ι → Shared D, (∀ q ∈ I, 0 < w (f q)) ∧ ∀ c t, t ∈ T.root.times →
      (∑ q ∈ T.activePart I t, if f q = c then T.rounded.height q.label else 0) ≤
        (1+error D/16) * (∑ q ∈ T.activePart I t, T.rounded.height q.label * w c) + slack c := by
  classical
  by_cases hn : I.Nonempty
  · obtain ⟨m,hm,hmax⟩ := exists_max_image I T.rankedInstance.height hn
    obtain ⟨f,hf,hr⟩ := Sweep.common_weighted T.rankedInstance (T.rankedInstance.pos m).le
      hmax (error_pos T.large) (error_small T.large) (hw m hm).nonnegative (hw m hm).unit
    refine ⟨f,hf,fun c t ht => ?_⟩
    by_cases hp : 0 < w c
    · have h := hr c (T.clock t)
      rw [demand_eq hI ht,demand_eq hI ht] at h
      exact h.trans (add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hw m hm).small c hp) (by norm_num)) (error_pos T.large).le) _)
    · have he := le_antisymm (not_lt.mp hp) ((hw m hm).nonnegative c)
      have hz : (∑ q ∈ T.activePart I t, if f q = c then T.rounded.height q.label else 0) = 0 := by
        refine sum_eq_zero fun q hq => ite_eq_right ?_
        intro he'
        exact hp (he' ▸ hf q (activePart_mem.mp hq).1)
      simpa [hz,he] using slack_nonneg T.large c
  · refine ⟨fun _ => none,?_,?_⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]
    intro c t _
    simpa [not_nonempty_iff_eq_empty.mp hn,activePart] using slack_nonneg T.large c

end DSA.Parameters.Trial
