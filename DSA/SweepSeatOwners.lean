/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatLevels
public import DSA.TimeOwner

@[expose] public section

/-!
# A single placement for every long request

The shared state at a node fixes one source for an entire large request
and one vector for an entire tiny request. Each long request belongs to
exactly one node. Summing over levels therefore counts its load once at
each covered slot.
-/

namespace DSA.Sweep.Seats.System

open Finset DSA.Time

variable {ι δ : Type} (T : System ι δ)

/-- The last node of a long request. -/
def Owns (i : ι) (p : ℕ × Node ι) : Prop :=
  Owner T.X T.α T.a T.R i p.1 p.2 ∧ Long T.X (marks T.X T.α p.2) i

def IsLong (i : ι) : Prop := ∃ p, T.Owns i p

variable {T} {i : ι} {U : Node ι} {d : ℕ} {p q : ℕ × Node ι}

theorem owns_iff (hu : T.atLevel d U) :
    T.Owns i (d,U) ↔ i ∈ U.jobs ∧ Long T.X (marks T.X T.α U) i := by
  refine ⟨fun h => ⟨h.1.job, h.2⟩, ?_⟩
  rintro ⟨hi,hl⟩
  refine ⟨⟨hu, hi, ?_⟩, hl⟩
  intro V hv hj
  obtain ⟨m, hm⟩ := card_pos.mp (show 0 < (hits T.X (marks T.X T.α U) i).card from
    lt_of_lt_of_le (by decide : 0 < 3) hl)
  obtain ⟨hm', hmi⟩ := mem_filter.mp hm
  obtain ⟨s, k, rfl⟩ := (mem_children.mp hv).2
  have he : m ∈ slots T.X U.jobs U.times (marks T.X T.α U) T.a s k :=
    ((mem_inherit T.X).mp hj).2.2 _ ((marked T.X T.α U).subset hm') hmi
  exact slots_nomark he hm'

theorem Owns.unique (h : T.Owns i p) (h' : T.Owns i q) : p = q :=
  Prod.ext (h.1.unique h'.1 T.starts).1 (h.1.unique h'.1 T.starts).2

theorem Owns.big (h : T.Owns i p) (hh : T.h₀ < T.X.height i) :
    i ∈ (layer h.1.node).big := (big_iff _ _).mpr ⟨h.1.job, h.2, hh⟩

theorem Owns.tiny (h : T.Owns i p) (hh : T.X.height i ≤ T.h₀) :
    i ∈ (layer h.1.node).tiny := (tiny_iff _ _).mpr ⟨h.1.job, h.2, hh⟩

variable [Fintype δ] [DecidableEq δ]

noncomputable def localAmount (h : T.Owns i p) (j : δ) : ℚ :=
  if T.h₀ < T.X.height i then
    if (state h.1.node).source ((layer h.1.node).seat i) = j then T.X.height i else 0
  else portion T.X T.F (state h.1.node).shares i j

/-- Only long requests are given nonzero allocations by this construction. -/
noncomputable def allocation (T : System ι δ) (i : ι) : δ → ℚ := by
  classical
  exact if h : T.IsLong i then localAmount h.choose_spec else fun _ => 0

theorem Owns.assigned (h : T.Owns i p) : T.allocation i = localAmount h := by
  classical
  have he : T.IsLong i := ⟨p,h⟩
  rw [allocation, dite_eq_left he]
  have ht (q : ℕ × Node ι) (hq : T.Owns i q) : localAmount hq = localAmount h := by
    obtain rfl := h.unique hq
    rfl
  exact ht _ he.choose_spec

theorem Owns.assigned_big (h : T.Owns i p) (hh : T.h₀ < T.X.height i) :
    T.allocation i = fun j =>
      if (state h.1.node).source ((layer h.1.node).seat i) = j then T.X.height i else 0 := by
  rw [h.assigned]
  funext j
  simp [localAmount, hh]

theorem Owns.assigned_tiny (h : T.Owns i p) (hh : T.X.height i ≤ T.h₀) :
    T.allocation i = portion T.X T.F (state h.1.node).shares i := by
  rw [h.assigned]
  funext j
  simp [localAmount, not_lt.mpr hh]

theorem IsLong.total (h : T.IsLong i) : ∑ j, T.allocation i j = T.X.height i := by
  obtain ⟨p, hp⟩ := h
  rcases lt_or_ge T.h₀ (T.X.height i) with h | h
  · rw [hp.assigned_big h]
    simp
  · rw [hp.assigned_tiny h]
    exact (state hp.1.node).total.portion_sum T.f_pos i

theorem allocation_nonneg (T : System ι δ) (i : ι) (j : δ) : 0 ≤ T.allocation i j := by
  classical
  by_cases h : T.IsLong i
  · obtain ⟨p, hp⟩ := h
    rcases lt_or_ge T.h₀ (T.X.height i) with h | h
    · rw [hp.assigned_big h]
      dsimp only
      split <;> first | exact (T.X.pos i).le | exact le_rfl
    · rw [hp.assigned_tiny h]
      exact mul_nonneg (div_nonneg (T.X.pos i).le T.f_pos.le) ((state hp.1.node).total.nonneg _)
  · simp [allocation, h]

/-- The active long requests charged at a level. -/
noncomputable def occupied (T : System ι δ) (d : ℕ) (t : ℚ) : Finset ι := by
  classical
  exact T.R.jobs.filter fun i => T.X.Active i t ∧ ∃ U, T.Owns i (d,U)

omit [Fintype δ] [DecidableEq δ] in
theorem mem_occupied {t : ℚ} : i ∈ T.occupied d t ↔ T.X.Active i t ∧ ∃ U, T.Owns i (d,U) := by
  classical
  rw [occupied, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by
    obtain ⟨_, ho⟩ := h.2
    exact subset_root ho.1.node ho.1.job, h⟩⟩

omit [Fintype δ] [DecidableEq δ] in
theorem occupied_iff {t : ℚ} (ht : t ∈ T.R.times) (hu : T.atLevel d U) (hu' : t ∈ U.times) :
    i ∈ T.occupied d t ↔ T.X.Active i t ∧ T.Owns i (d,U) := by
  rw [mem_occupied]
  refine ⟨?_, fun h => ⟨h.1, U, h.2⟩⟩
  rintro ⟨hi, V, hv⟩
  obtain rfl := level_unique hu hv.1.node hu' (level_covers hv.1.node hv.1.job ht hi)
  exact ⟨hi, hv⟩

variable (T)

theorem charge_eq (d : ℕ) {t : ℚ} (ht : t ∈ T.R.times) (w : δ → ℚ) :
    T.charge d t w = ∑ i ∈ T.occupied d t, value (T.allocation i) w := by
  classical
  unfold charge
  by_cases hn : ∃ U, T.atLevel d U ∧ t ∈ U.times
  · obtain ⟨U, hu, hut⟩ := hn
    rw [T.atSlot_eq hu hut]
    have hb : active T.X (layer hu).big t =
        (T.occupied d t).filter fun i => T.h₀ < T.X.height i := by
      ext i
      rw [active, mem_filter, big_iff, mem_filter, occupied_iff ht hu hut, owns_iff hu]
      tauto
    have hs : active T.X (layer hu).tiny t =
        (T.occupied d t).filter fun i => ¬ T.h₀ < T.X.height i := by
      ext i
      rw [active, mem_filter, tiny_iff, mem_filter, occupied_iff ht hu hut, owns_iff hu, not_lt]
      tauto
    rw [Layer.used, tinyUse, hb, hs, ← sum_filter_add_sum_filter_not (T.occupied d t)
      (fun i => T.h₀ < T.X.height i) (fun i => value (T.allocation i) w)]
    congr 1
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hi, hh⟩ := mem_filter.mp hi
      have h := ((occupied_iff ht hu hut).mp hi).2
      rw [h.assigned_big hh, value]
      simp [ite_mul]
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hi, hh⟩ := mem_filter.mp hi
      have h := ((occupied_iff ht hu hut).mp hi).2
      rw [h.assigned_tiny (le_of_not_gt hh)]
  · have he : T.occupied d t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hit, U, hu⟩ := mem_occupied.mp hi
      exact hn ⟨U, hu.1.node, level_covers hu.1.node hu.1.job ht hit⟩
    rw [T.atSlot_zero hn, he, sum_empty]

theorem assignment_sum (p : ℕ) (hα : T.α = 1/((p+1:ℕ):ℚ))
    (cap : ∀ t, load T.X T.R.jobs t ≤ 1) {t : ℚ} (ht : t ∈ T.R.times) (w : δ → ℚ) :
    ∑ d ∈ range (p+1), T.charge d t w =
      ∑ i ∈ active T.X T.R.jobs t, value (T.allocation i) w := by
  classical
  simp_rw [fun d => T.charge_eq d ht w, occupied, sum_filter]
  rw [active, sum_filter, sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hit : T.X.Active i t
  · rw [ite_eq_left hit]
    by_cases h : T.IsLong i
    · obtain ⟨⟨d,U⟩, ho⟩ := h
      obtain ⟨e, he, P, hp⟩ := owner_exists (Nat.succ_pos p) cap T.starts T.a hi
      rw [← hα] at hp
      have hd : d = e := (ho.1.unique hp T.starts).1
      rw [sum_eq_single_of_mem d (mem_range.mpr (hd ▸ he))]
      · exact ite_eq_left ⟨hit, U, ho⟩
      · intro j _ hj
        exact ite_eq_right fun h => by
          obtain ⟨V, hv⟩ := h.2
          exact hj (congrArg Prod.fst (hv.unique ho))
    · simp [allocation,h,value]
  · simp [hit]

/-- Every originally long request has a single allocation. For all
nonnegative source prices we pay for these allocations only by the
placements of virtual copies and the stated amount of extra overflow. -/
theorem restored (p : ℕ) (hα : T.α = 1/((p+1:ℕ):ℚ))
    (cap : ∀ t, load T.X T.R.jobs t ≤ 1) {t : ℚ} (ht : t ∈ T.R.times)
    (w : δ → ℚ) (hw : ∀ j, 0 ≤ w j) :
    ∑ i ∈ active T.X T.R.jobs t, value (T.allocation i) w ≤
      (∑ d ∈ range p, T.supplied d t w) + (((T.H.card:ℚ)+1)*T.F + p*T.a)*w T.o := by
  rw [← T.assignment_sum p hα cap ht]
  exact T.restore_levels p ht w hw

end DSA.Sweep.Seats.System
