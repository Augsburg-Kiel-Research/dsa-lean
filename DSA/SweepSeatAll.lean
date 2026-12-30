/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatCopies

@[expose] public section

/-!
# Restoring the original family

Real members of the comparison keep their original placements. The
restored long requests draw on virtual copies and the extra overflow
budget. The final amounts are fixed for the lifetime of each request.
-/
namespace DSA.Sweep.Seats.System

open Finset DSA.Time

variable {ι δ : Type} (T : System ι δ)

/-- The comparison family occupying a given slot. -/
noncomputable def current (p : ℕ) (t : ℚ) : Finset (Ranked ι) := by
  classical
  exact (Ranked.family T.X T.α T.a T.R (p+1)).filter fun q => Ranked.Active T.X q t

theorem current_iff (p : ℕ) (t : ℚ) : T.Current p t (T.current p t) := by
  classical
  intro q
  simp [current]

noncomputable def realSource (g : Ranked ι → δ) (i : ι) : δ := by
  classical
  exact if h : ∃ z : ℕ × Node ι, Owner T.X T.α T.a T.R i z.1 z.2 then
    g ⟨i,h.choose.1,h.choose.2,none⟩ else T.o

variable {T} {p d : ℕ} {t : ℚ} {i : ι} {U : Node ι}
    {Q : Finset (Ranked ι)} {g : Ranked ι → δ}

theorem realSource_eq (ho : Owner T.X T.α T.a T.R i d U) :
    T.realSource g i = g ⟨i,d,U,none⟩ := by
  classical
  have he : ∃ z : ℕ × Node ι, Owner T.X T.α T.a T.R i z.1 z.2 := ⟨(d,U),ho⟩
  rw [realSource, dite_eq_left he]
  obtain ⟨rfl,rfl⟩ := he.choose_spec.unique ho T.starts
  rfl

theorem not_long_of_real (h : Ranked.Valid T.X T.α T.a T.R (p+1) ⟨i,d,U,none⟩) :
    ¬ T.IsLong i := by
  rintro ⟨⟨e,V⟩,hv⟩
  obtain ⟨rfl,rfl⟩ := hv.1.unique h.2.1 T.starts
  exact h.2.2 hv.2

theorem real_exists (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1)
    (ht : t ∈ T.R.times) (hi : i ∈ active T.X T.R.jobs t) (hn : ¬T.IsLong i) :
    ∃ d U, Ranked.Valid T.X T.α T.a T.R (p+1) ⟨i,d,U,none⟩ ∧
      Ranked.Active T.X ⟨i,d,U,none⟩ t := by
  obtain ⟨hi,hit⟩ := mem_filter.mp hi
  obtain ⟨d,hd,U,hu⟩ := owner_exists (Nat.succ_pos p) cap T.starts T.a hi
  rw [← hα] at hu
  exact ⟨d,U,⟨hd,hu,fun hl => hn ⟨(d,U),hu,hl⟩⟩,level_covers hu.node hu.job ht hit,hit⟩

variable [Fintype δ] [DecidableEq δ]

/-- Single time-independent vector of heights for each original request. -/
noncomputable def finalAmount (T : System ι δ) (g : Ranked ι → δ) (i : ι) (j : δ) : ℚ := by
  classical
  exact if T.IsLong i then T.allocation i j
    else if T.realSource g i = j then T.X.height i else 0

theorem final_nonneg (T : System ι δ) (g : Ranked ι → δ) (i : ι) (j : δ) :
    0 ≤ T.finalAmount g i j := by
  unfold finalAmount
  split
  · exact allocation_nonneg _ _ _
  · split <;> first | exact (T.X.pos i).le | exact le_rfl

theorem final_total (T : System ι δ) (g : Ranked ι → δ) (i : ι) :
    ∑ j, T.finalAmount g i j = T.X.height i := by
  classical
  by_cases h : T.IsLong i
  · simpa [finalAmount,h] using h.total
  · simp [finalAmount,h]

theorem final_single (T : System ι δ) (g : Ranked ι → δ) (hh : T.h₀ < T.X.height i) :
    ∃ j, ∀ k, T.finalAmount g i k = if j = k then T.X.height i else 0 := by
  classical
  by_cases h : T.IsLong i
  · obtain ⟨z,hz⟩ := id h
    exact ⟨_, fun k => by rw [finalAmount, ite_eq_left h, hz.assigned_big hh]⟩
  · exact ⟨T.realSource g i, fun k => by simp [finalAmount,h]⟩

open scoped Classical in
omit [Fintype δ] in
theorem real_budget (hq : T.Current p t Q) (hα : T.α = 1/((p+1:ℕ):ℚ))
    (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (ht : t ∈ T.R.times) (g : Ranked ι → δ) (j : δ) :
    (∑ q ∈ Q.filter (fun q => ¬q.copy.isSome), if g q = j then T.X.height q.label else 0) =
    ∑ i ∈ active T.X T.R.jobs t, if ¬T.IsLong i then
      (if T.realSource g i = j then T.X.height i else 0) else 0 := by
  classical
  rw [← sum_filter (fun i => ¬T.IsLong i)]
  refine sum_bij (fun q _ => q.label) ?_ ?_ ?_ ?_
  · rintro ⟨i,d,U,_|V⟩ h
    · obtain ⟨hv,ha⟩ := (hq _).mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨subset_root hv.2.1.node hv.2.1.job,
        (hv.original ha).2⟩,not_long_of_real hv⟩
    · simp at h
  · intro q h r hr he
    obtain ⟨hv,ha⟩ := (hq _).mp (mem_filter.mp h).1
    obtain ⟨hw,hb⟩ := (hq _).mp (mem_filter.mp hr).1
    exact hv.unique hw T.starts ha hb he
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨d,U,hv,ha⟩ := real_exists hα cap ht hi hn
    exact ⟨⟨i,d,U,none⟩, mem_filter.mpr ⟨(hq _).mpr ⟨hv,ha⟩,by simp⟩,rfl⟩
  · rintro ⟨i,d,U,_|V⟩ h
    · obtain ⟨hv,_⟩ := (hq _).mp (mem_filter.mp h).1
      rw [realSource_eq (T := T) hv.2.1]
    · simp at h

/-- All originals together obey each comparison load bound, with
extra overflow at most (number of height classes + 1) f + p a
when there are p+1 levels. -/
theorem final_budget (hq : T.Current p t Q) (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (ht : t ∈ T.R.times)
    (j : δ) :
    ∑ i ∈ active T.X T.R.jobs t, T.finalAmount g i j ≤
      (∑ q ∈ Q, if g q = j then T.X.height q.label else 0) +
      (if T.o = j then ((T.H.card:ℚ)+1)*T.F + p*T.a else 0) := by
  classical
  rw [← sum_filter_add_sum_filter_not Q (fun q => q.copy.isSome)
    (fun q => if g q = j then T.X.height q.label else 0),real_budget hq hα cap ht g j,
    add_right_comm]
  refine le_trans (le_of_eq ?_) (add_le_add_left (source_budget hq hg hα cap ht j) _)
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : T.IsLong i <;> simp [finalAmount,allocation,h]

theorem seat_source (hg : T.Matches p g) (hu : T.atLevel d U) (hd : d < p+1)
    (u : Seat) (hne : (state hu).source u ≠ T.o) :
    ∃ q, Ranked.Valid T.X T.α T.a T.R (p+1) q ∧ (∀ t ∈ U.times, Ranked.Active T.X q t) ∧
      g q = (state hu).source u ∧ T.X.height q.label = u.1 := by
  induction d generalizing U with
  | zero => exact (hne rfl).elim
  | succ d ih =>
    obtain ⟨P,hp,hc⟩ := level_next.mp hu
    rcases (state_origin hp hu hc).seats u with he | ho | ⟨i,hi,hcov,hh,he⟩
    · obtain ⟨q,hv,ht,hg,hh⟩ := ih hp (Nat.lt_of_succ_lt hd) (he ▸ hne)
      exact ⟨q,hv,fun t ht' => ht t ((child_step hc).times ht'),hg.trans he.symm,hh⟩
    · exact (hne ho).elim
    · obtain ⟨hi,hl,_⟩ := (big_iff hp i).mp hi
      have hv := (Ranked.virtual_iff hp hd hc).mpr ⟨hi,hl,hcov⟩
      exact ⟨_,hv,fun _ ht => ht,(hg _ _ _ _ hv).symm.trans he.symm,hh⟩

theorem tiny_source (hg : T.Matches p g) (hu : T.atLevel d U) (hd : d < p+1)
    (j : δ) (hne : j ≠ T.o) (hj : 0 < (state hu).shares j) :
    ∃ q, Ranked.Valid T.X T.α T.a T.R (p+1) q ∧ (∀ t ∈ U.times, Ranked.Active T.X q t) ∧
      g q = j ∧ T.X.height q.label ≤ T.h₀ := by
  induction d generalizing U with
  | zero => simp [state,root,hne] at hj
  | succ d ih =>
    obtain ⟨P,hp,hc⟩ := level_next.mp hu
    rcases (state_origin hp hu hc).tiny j hj with h | ho | ⟨i,hi,hcov,he⟩
    · obtain ⟨q,hv,ht,hg,hh⟩ := ih hp (Nat.lt_of_succ_lt hd) h
      exact ⟨q,hv,fun t ht' => ht t ((child_step hc).times ht'),hg,hh⟩
    · exact (hne ho).elim
    · obtain ⟨hi,hl,hh⟩ := (tiny_iff hp i).mp hi
      have hv := (Ranked.virtual_iff hp hd hc).mpr ⟨hi,hl,hcov⟩
      exact ⟨_,hv,fun _ ht => ht,(hg _ _ _ _ hv).symm.trans he.symm,hh⟩

/-- A nonoverflow source of positive mass can be traced to one
comparison request covering the entire lifetime on the root slots.
The height is preserved exactly unless both requests are tiny. -/
theorem final_origin (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (hi : i ∈ T.R.jobs)
    {j : δ} (hne : j ≠ T.o) (hj : 0 < T.finalAmount g i j) :
    ∃ q, Ranked.Valid T.X T.α T.a T.R (p+1) q ∧
      (∀ t ∈ T.R.times, T.X.Active i t → Ranked.Active T.X q t) ∧
      g q = j ∧ (T.X.height q.label = T.X.height i ∨
        T.X.height q.label ≤ T.h₀ ∧ T.X.height i ≤ T.h₀) := by
  classical
  obtain ⟨d,hd,U,hu⟩ := owner_exists (Nat.succ_pos p) cap T.starts T.a hi
  rw [← hα] at hu
  have coversU := fun t ht ha => level_covers hu.node hu.job (t := t) ht ha
  by_cases hl : Long T.X (marks T.X T.α U) i
  · have ho : T.Owns i (d,U) := ⟨hu,hl⟩
    rw [finalAmount, ite_eq_left (show T.IsLong i from ⟨_,ho⟩)] at hj
    rcases lt_or_ge T.h₀ (T.X.height i) with hh | hh
    · rw [ho.assigned_big hh] at hj
      have he : (state hu.node).source ((layer hu.node).seat i) = j := by
        by_contra hn
        simp [hn] at hj
      obtain ⟨q,hv,ht,hq,hb⟩ :=
        seat_source hg hu.node hd ((layer hu.node).seat i) (he.symm ▸ hne)
      exact ⟨q,hv,fun t h ha => ht _ (coversU t h ha),hq.trans he,
        Or.inl (hb.trans ((layer hu.node).proper.height i (ho.big hh)))⟩
    · rw [ho.assigned_tiny hh,portion] at hj
      have hpos : 0 < (state hu.node).shares j :=
        pos_of_mul_pos_right hj (div_nonneg (T.X.pos i).le T.f_pos.le)
      obtain ⟨q,hv,ht,hq,hb⟩ := tiny_source hg hu.node hd j hne hpos
      exact ⟨q,hv,fun t h ha => ht _ (coversU t h ha),hq,Or.inr ⟨hb,hh⟩⟩
  · have hv : Ranked.Valid T.X T.α T.a T.R (p+1) ⟨i,d,U,none⟩ := ⟨hd,hu,hl⟩
    rw [finalAmount, ite_eq_right (not_long_of_real hv), realSource_eq (T := T) hu] at hj
    refine ⟨_,hv,fun t h ha => ⟨coversU t h ha,ha⟩,?_,Or.inl rfl⟩
    by_contra hn
    simp [hn] at hj

end DSA.Sweep.Seats.System
