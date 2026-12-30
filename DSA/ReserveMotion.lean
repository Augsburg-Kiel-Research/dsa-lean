/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveGaps
public import DSA.ReserveComparison

/-!
# Threshold histories from actual stop and continuation decisions

An action is either continuation or a stop with a cutoff and one draw.
The measured transition matrices sum the widths of address atoms. Their
row and column sums give the old and new populations, respectively.
The same update supplies the virtual survival test, including the atoms
that freeze at the current stop.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K A X T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

namespace Status

abbrev Action (D : ℕ) := Option (ℕ × Fin (Draw.samples D))

def act (a : Status D) : Action D → Status D
  | none => a
  | some (k,z) => a.renew k z

def point (a : Status D) : Point D :=
  if h : a.threshold ≤ a.index.val then
    .available ⟨a.threshold,h.trans_lt a.index.isLt⟩
  else .frozen a.index

def next (a : Status D) (c : Action D) : Option (Fin D) :=
  if h : (a.act c).threshold < D then some ⟨_,h⟩ else none

theorem threshold_mono (a : Status D) (c : Action D) :
    a.threshold ≤ (a.act c).threshold := by
  cases c with
  | none => exact le_rfl
  | some p =>
    obtain ⟨k,z⟩ := p
    rw [act, threshold_renew]
    exact le_max_left _ _

theorem frozen_forever (a : Status D) (c : Action D) (h : a.frozen) :
    (a.act c).frozen ∧ (a.act c).index = a.index := by
  cases c with
  | none => exact ⟨h,rfl⟩
  | some p =>
    obtain ⟨k,z⟩ := p
    exact (index_frozen z (lt_of_lt_of_le h (le_max_left a.threshold k))).symm

theorem point_frozen {a : Status D} (h : a.frozen) :
    a.point = .frozen a.index := by simp [point, not_le.mpr h]

theorem index_le (a : Status D) : a.point.level ≤ a.index := by
  unfold point
  split
  · exact Fin.le_def.mpr ‹_›
  · exact le_rfl

theorem level_le (a : Status D) : a.point.level.val ≤ a.threshold := by
  unfold point
  split
  · exact le_rfl
  · exact (lt_of_not_ge ‹_›).le

theorem cutoff_ge (a : Status D) (c : Action D) :
    reaches a.point.level (a.next c) := by
  unfold next
  split
  · exact Fin.le_def.mpr (a.level_le.trans (a.threshold_mono c))
  · exact trivial

theorem test (a : Status D) (c : Action D) :
    (a.act c).frozen ↔ a.index.val < (a.act c).threshold := by
  cases c with
  | none => exact Iff.rfl
  | some p =>
    obtain ⟨k,z⟩ := p
    rw [act, threshold_renew]
    rcases lt_or_ge a.index.val (max a.threshold k) with h | h
    · exact iff_of_true (index_frozen z h).2 h
    · exact iff_of_false (not_lt.mpr (index_active z h)) (not_lt.mpr h)

theorem same_index {a : Status D} {c : Action D} (h : (a.act c).frozen) :
    (a.act c).index = a.index := by
  cases c with
  | none => rfl
  | some p =>
    obtain ⟨k,z⟩ := p
    have hh := (a.test _).mp h
    rw [act, threshold_renew] at hh
    exact (index_frozen z hh).1

theorem motion (a : Status D) (c : Action D) :
    (a.act c).point = a.point.update a.index (a.next c) := by
  by_cases h : a.threshold ≤ a.index.val
  · have eq : a.point = .available ⟨a.threshold,h.trans_lt a.index.isLt⟩ := by
      simp [point, h]
    rw [eq]
    by_cases h' : (a.act c).threshold ≤ a.index.val
    · have ha : (a.act c).threshold ≤ (a.act c).index.val :=
        le_of_not_gt (fun h₀ => not_lt.mpr h' ((a.test c).mp h₀))
      have ht := h'.trans_lt a.index.isLt
      simp [point,ha,next,ht,Point.update,Fin.lt_def,not_lt.mpr h']
    · have ha := (a.test c).mpr (lt_of_not_ge h')
      rw [point_frozen ha,same_index ha]
      unfold next
      split
      · simp [Point.update, Fin.lt_def, lt_of_not_ge h']
      · rfl
  · have hf : a.frozen := lt_of_not_ge h
    have hp := a.frozen_forever c hf
    rw [point_frozen hp.1, point_frozen hf, hp.2]
    rfl

theorem available_next {a : Status D} {c : Action D} {v : Fin D}
    (h : (a.act c).point = .available v) : a.next c = some v := by
  unfold point at h
  split at h
  · rename_i hle
    cases h
    simp [next, hle.trans_lt (a.act c).index.isLt]
  · contradiction

end Status

variable [Fintype A]

def population (w : A → K) (a : A → Status D) (u : Fin D) :=
  ∑ x, if (a x).point = .available u then w x else 0

/-- Identities with actual old and new statuses. -/
structure Observed (w : A → K) (a : A → Status D) (c : A → Status.Action D)
    (b : Sample K X T D) : Prop where
  exposure : ∀ u v, b.exposure u v =
    ∑ x, if (a x).point = .available u ∧ (a x).next (c x) = v then w x else 0
  survivors : ∀ u v, b.surviving u v =
    ∑ x, if (a x).point = .available u ∧ ((a x).act (c x)).point = .available v
      then w x else 0
  passing : ∀ u v q, b.passing u v q =
    ∑ x, Point.passes (w x) q (a x).point (a x).index ((a x).next (c x)) u v

namespace Observed

variable {w : A → K} {a : A → Status D} {c : A → Status.Action D}
  {b : Sample K X T D}

def transition (h : Observed w a c b) : Transition w (fun x => (a x).point)
    (fun x => ((a x).act (c x)).point) b where
  index x := (a x).index
  cutoff x := (a x).next (c x)
  index_ge x := (a x).index_le
  cutoff_ge x := (a x).cutoff_ge _
  result x := (a x).motion _
  passing := h.passing

variable [Fintype T] [Nonempty T]

omit [IsStrictOrderedRing K] in
theorem source (h : Observed w a c b) : b.step.source = population w a := by
  funext u
  have he : b.step.source u = ∑ v, b.exposure u v := by
    rw [Fintype.sum_option, add_comm]
    rfl
  rw [he]
  simp_rw [h.exposure]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : (a x).point = .available u <;> simp [hx]

omit [IsStrictOrderedRing K] in
theorem target (h : Observed w a c b) :
    b.step.target = population w (fun x => (a x).act (c x)) := by
  funext v
  change (∑ u, b.surviving u v) = _
  simp_rw [h.survivors]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hy : ((a x).act (c x)).point = .available v
  · cases hx : (a x).point with
    | available u => simp [hy]
    | frozen j =>
      rw [Status.motion,hx] at hy
      contradiction
  · simp [hy]

omit [Fintype T] [Nonempty T] [LinearOrder K] [IsStrictOrderedRing K] in
theorem ascending (h : Observed w a c b) {u v : Fin D} (hlt : v < u) :
    b.exposure u (some v) = 0 := by
  rw [h.exposure]
  apply sum_eq_zero
  intro x _
  apply ite_eq_right
  rintro ⟨hp,hn⟩
  have hh := (a x).cutoff_ge (c x)
  rw [hp,hn] at hh
  exact not_le.mpr hlt hh

omit [Fintype T] [Nonempty T] in
theorem subset (h : Observed w a c b) (hw : ∀ x, 0 ≤ w x) (u v : Fin D) :
    b.surviving u v ≤ b.exposure u (some v) := by
  rw [h.survivors, h.exposure]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1,Status.available_next h.2⟩]
  · split <;> first | exact hw x | exact le_rfl

omit [Fintype T] [Nonempty T] [LinearOrder K] [IsStrictOrderedRing K] in
theorem actual (h : Observed w a c b) (u v : Fin D) :
    b.surviving u v = b.passing u (some v) v := by
  rw [h.survivors,h.passing]
  apply sum_congr rfl
  intro x _
  unfold Point.passes
  by_cases hu : (a x).point = .available u
  · by_cases hv : (a x).next (c x) = some v
    · rw [Status.motion,hu,hv,Point.update]
      rcases lt_or_ge (a x).index v with hlt | hge
      · simp [hlt,not_le.mpr hlt]
      · simp [hge,not_lt.mpr hge]
    · have h' : ((a x).act (c x)).point ≠ .available v :=
        fun e => hv (Status.available_next e)
      simp [h',hv]
  · simp [hu]

end Observed

/-- Two families of sampling tests. The diagonal and the strong survival
estimate follow from the observed transitions. -/
structure WidthTests (b : Sample K X T D) (e : K) : Prop where
  virtual : ∀ u v q, u < q → reaches q v →
    b.passing u v q / weight q ≤ b.exposure u v / weight u + e / (D + 1 : K)
  old : ∀ u v t, b.oldIndex u v t ≤ rate u * b.exposure u v + e

/-- Geometric inputs to the reserve, separate from sampling. -/
structure Charges [Fintype X] (allowed : Fin D → X → Prop) (b : Sample K X T D)
    (e : K) : Prop where
  nonneg : ∀ u v t, 0 ≤ b.charged u v t
  parts : ∀ u v t,
    b.charged u v t ≤ b.useful u v t + b.omitted u v t + b.overhang u v t
  index : ∀ u v t, b.useful u v t ≤ b.oldIndex u v t
  omitted : ∀ u v t, b.omitted u v t ≤ e
  overhang : ∀ u v t, b.overhang u v t ≤ e
  freed_nn : ∀ u v x, 0 ≤ b.freed u v x
  support : ∀ u v x, ¬ allowed v x → b.freed u v x = 0
  freed : ∀ u v t, b.useful u (some v) t ≤ ∑ x, b.freed u v x

variable [Fintype X] {allowed : Fin D → X → Prop} {e : K} {w : A → K}
  {a : A → Status D} {c : A → Status.Action D} {b : Sample K X T D}

theorem Observed.tests (h : Observed w a c b) (hw : ∀ x, 0 ≤ w x)
    (ht : WidthTests b e) (hg : Charges allowed b e) : b.Tests allowed e where
  exposure_nn u v := by
    rw [h.exposure]
    refine sum_nonneg fun x _ => ?_
    split <;> first | exact hw x | exact le_rfl
  ascending _ _ := h.ascending
  surviving_nn u v := by
    rw [h.survivors]
    refine sum_nonneg fun x _ => ?_
    split <;> first | exact hw x | exact le_rfl
  surviving_le := h.subset hw
  survives_test u v huv := by
    rw [h.actual]
    exact ht.virtual u (some v) v huv le_rfl
  passing_test := ht.virtual
  old_test := ht.old
  charge_nn := hg.nonneg
  parts := hg.parts
  useful_index := hg.index
  omitted_le := hg.omitted
  overhang_le := hg.overhang
  freed_nn := hg.freed_nn
  freed_support := hg.support
  useful_freed := hg.freed

/-- A trace with no assumptions about consistency of population sums or
about which points have already crossed a threshold. -/
inductive Trace (w : A → K) (allowed : Fin D → X → Prop) (e : K) :
    (A → Status D) → List (Sample K X T D × T) → (A → Status D) → Prop
  | nil (a : A → Status D) : Trace w allowed e a [] a
  | cons {a a' : A → Status D} {c : A → Status.Action D} {b : Sample K X T D}
      {t : T} {tail : List (Sample K X T D × T)} :
      Observed w a c b → WidthTests b e → Charges allowed b e →
      Trace w allowed e (fun x => (a x).act (c x)) tail a' →
      Trace w allowed e a ((b,t) :: tail) a'

variable {a' : A → Status D} {path : List (Sample K X T D × T)}

omit [IsStrictOrderedRing K] in
theorem Trace.history (h : Trace w allowed e a path a') :
    History w (fun x => (a x).point) path (fun x => (a' x).point) := by
  induction h with
  | nil => exact .nil _
  | cons h _ _ _ ih => exact .cons h.transition ih

omit [IsStrictOrderedRing K] in
theorem Trace.fixed (h : Trace w allowed e a path a') {x : A} (hf : (a x).frozen) :
    (a' x).frozen ∧ (a' x).index = (a x).index := by
  induction h with
  | nil => exact ⟨hf,rfl⟩
  | @cons a a' c _ _ _ _ _ _ _ ih =>
    have h₁ := (a x).frozen_forever (c x) hf
    have h₂ := ih h₁.1
    exact ⟨h₂.1,h₂.2.trans h₁.2⟩

variable [Fintype T] [Nonempty T]

theorem Trace.run (h : Trace w allowed e a path a') (hw : ∀ x, 0 ≤ w x) :
    Sample.Run allowed e (population w a) path := by
  induction h with
  | nil => exact .nil _
  | cons ho ht hg _ ih =>
    rw [← ho.source]
    rw [← ho.target] at ih
    exact .cons (ho.tests hw ht hg) ih

theorem Trace.from_start {first : Fin D} (h : Trace w allowed e a path a')
    (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x = 1)
    (hs : ∀ x, (a x).point = .available first) :
    Sample.Run allowed e (initial first) path := by
  have he : population w a = initial first := by
    funext u
    by_cases h : u = first
    · subst u; simp [population,initial,hs,h₁]
    · simp [population,initial,hs,h,Ne.symm h]
  rw [← he]
  exact h.run hw

end DSA.Reserve
