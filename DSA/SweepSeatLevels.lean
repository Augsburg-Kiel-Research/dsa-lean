/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatTree
public import DSA.TimeLayers

@[expose] public section

/-!
# One simultaneous assignment on the entire marked tree

At depth d and node U the incoming reserve is a function of U and d.
A nonempty child uniquely determines its parent. We therefore assign
the long requests at every node before fixing a slot or the source
whose load we want to bound.
-/

namespace DSA.Sweep.Seats

open Finset DSA.Time

variable {ι δ : Type}

/-- Parameters shared by the tree. The virtual placement indexed by d,
V and i belongs to the copy of the depth-d long request i covering
the child V. -/
structure System (ι δ : Type) where
  X : Instance ι
  R : Node ι
  α : ℚ
  a : ℚ
  h₀ : ℚ
  H : Finset ℚ
  o : δ
  virtual : ℕ → Node ι → ι → δ
  threshold : 0 < α
  variation : 0 < a
  positive : ∀ h ∈ H, 0 < h
  starts : ∀ i ∈ R.jobs, X.start i ∈ R.times
  heights : ∀ i ∈ R.jobs, h₀ < X.height i → X.height i ∈ H

namespace System

variable (T : System ι δ)

abbrev atLevel (d : ℕ) (U : Node ι) := U ∈ level T.X T.α T.a T.R d
abbrev Child (U V : Node ι) := V ∈ children T.X T.α T.a U
abbrev S := seats T.H (2*T.α)
abbrev F := 2*T.α

theorem f_pos : 0 < T.F := mul_pos (by norm_num) T.threshold
theorem seat_nonneg (u : Seat) (hu : u ∈ T.S) : 0 ≤ u.1 := (T.positive _ (mem_seats.mp hu).1).le

variable {T} {d : ℕ} {U V : Node ι}

theorem subset_root (hu : T.atLevel d U) : U.jobs ⊆ T.R.jobs := by
  induction d generalizing U with
  | zero => rw [level_start.mp hu]
  | succ d ih =>
    obtain ⟨P, hp, hc⟩ := level_next.mp hu
    exact (child_step hc).labels.trans (ih hp)

theorem layer_data (hu : T.atLevel d U) :
    ∃ L : Layer T.X T.S T.F,
      (∀ i, i ∈ L.big ↔ i ∈ U.jobs ∧ Long T.X (marks T.X T.α U) i ∧ T.h₀ < T.X.height i) ∧
      (∀ i, i ∈ L.tiny ↔ i ∈ U.jobs ∧ Long T.X (marks T.X T.α U) i ∧ T.X.height i ≤ T.h₀) :=
  layer_exists (marked T.X T.α U) T.threshold (fun _ hi => level_inside T.starts hu hi)
    (fun i hi => T.heights i (subset_root hu hi))

noncomputable def layer (hu : T.atLevel d U) : Layer T.X T.S T.F := (layer_data hu).choose

theorem big_iff (hu : T.atLevel d U) (i : ι) :
    i ∈ (layer hu).big ↔ i ∈ U.jobs ∧ Long T.X (marks T.X T.α U) i ∧ T.h₀ < T.X.height i :=
  (layer_data hu).choose_spec.1 i

theorem tiny_iff (hu : T.atLevel d U) (i : ι) :
    i ∈ (layer hu).tiny ↔ i ∈ U.jobs ∧ Long T.X (marks T.X T.α U) i ∧ T.X.height i ≤ T.h₀ :=
  (layer_data hu).choose_spec.2 i

noncomputable def edge (hu : T.atLevel d U) (hc : T.Child U V) : Edge T.X δ T.S T.F T.a where
  parent := layer hu
  V := V.times
  nonempty := (mem_children.mp hc).1
  virtual := T.virtual d V
  variation := by
    obtain ⟨s, k, rfl⟩ := (mem_children.mp hc).2
    exact layer_variation (s := s) (k := k) (U := U.times) (A := U.jobs)
      (M := marks T.X T.α U) (layer hu) T.variation
      (fun i hi => ⟨((big_iff hu i).mp hi).1, ((big_iff hu i).mp hi).2.1⟩)
      (fun i hi => ⟨((tiny_iff hu i).mp hi).1, ((tiny_iff hu i).mp hi).2.1⟩)

theorem parent_unique {P Q : Node ι} (hp : T.atLevel d P) (hq : T.atLevel d Q)
    (hpv : T.Child P V) (hqv : T.Child Q V) : P = Q := by
  obtain ⟨t, ht⟩ := (mem_children.mp hpv).1
  exact level_unique hp hq ((child_step hpv).times ht) ((child_step hqv).times ht)

variable [Fintype δ] [DecidableEq δ]

/-- At every node, choose the reserve with the same predecessor rule. -/
noncomputable def state : ∀ {d : ℕ} {U : Node ι}, T.atLevel d U → Reserve δ T.F
  | 0, _, _ => root T.o T.f_pos
  | _+1, _, hu =>
    let hp := (level_next.mp hu).choose_spec
    advance T.o T.f_pos T.seat_nonneg (state hp.1) (edge hp.1 hp.2)

theorem state_child (hu : T.atLevel d U) (hv : T.atLevel (d+1) V) (hc : T.Child U V) :
    state hv = advance T.o T.f_pos T.seat_nonneg (state hu) (edge hu hc) := by
  let hp := (level_next.mp hv).choose_spec
  obtain rfl := parent_unique hu hp.1 hc hp.2
  rfl

theorem state_origin (hu : T.atLevel d U) (hv : T.atLevel (d+1) V) (hc : T.Child U V) :
    Origin (edge hu hc) T.o (state hu) (state hv) := by
  rw [state_child hu hv hc]
  exact ((edge hu hc).transition (state hu) T.o T.f_pos T.seat_nonneg).choose_spec.1

variable (T)

/-- At most one node per level contains a specified time. -/
noncomputable def atSlot (d : ℕ) (t : ℚ)
    (g : ∀ U, T.atLevel d U → ℚ) : ℚ := by
  classical
  exact if h : ∃ U, T.atLevel d U ∧ t ∈ U.times then
    g h.choose h.choose_spec.1 else 0

omit [Fintype δ] [DecidableEq δ] in
theorem atSlot_eq {t : ℚ} (hu : T.atLevel d U) (ht : t ∈ U.times)
    (g : ∀ Z, T.atLevel d Z → ℚ) : T.atSlot d t g = g U hu := by
  classical
  have he : ∃ Z, T.atLevel d Z ∧ t ∈ Z.times := ⟨U,hu,ht⟩
  unfold atSlot
  rw [dite_eq_left he]
  obtain rfl := level_unique hu he.choose_spec.1 ht he.choose_spec.2
  rfl

omit [Fintype δ] [DecidableEq δ] in
theorem atSlot_zero {t : ℚ} (h : ¬∃ U, T.atLevel d U ∧ t ∈ U.times)
    (g : ∀ Z, T.atLevel d Z → ℚ) : T.atSlot d t g = 0 := by
  classical
  simp [atSlot, h]

noncomputable def charge (d : ℕ) (t : ℚ) (w : δ → ℚ) :=
  T.atSlot d t fun _ hu => (layer hu).used (state hu) w t

noncomputable def pool (d : ℕ) (t : ℚ) (w : δ → ℚ) :=
  T.atSlot d t fun _ hu => (state hu).score T.S w

noncomputable def supplied (d : ℕ) (t : ℚ) (w : δ → ℚ) :=
  T.atSlot (d+1) t fun _ hv =>
    let hp := (level_next.mp hv).choose_spec
    (edge hp.1 hp.2).provided w

omit [Fintype δ] [DecidableEq δ] in
theorem supplied_eq {t : ℚ} (w : δ → ℚ) (hu : T.atLevel d U)
    (hc : T.Child U V) (ht : t ∈ V.times) :
    T.supplied d t w = (edge hu hc).provided w := by
  have hv : T.atLevel (d+1) V := level_next.mpr ⟨U, hu, hc⟩
  unfold supplied
  rw [T.atSlot_eq hv ht]
  let hp := (level_next.mp hv).choose_spec
  obtain rfl := parent_unique hu hp.1 hc hp.2
  rfl

theorem charge_le (d : ℕ) (t : ℚ) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    T.charge d t w ≤ T.pool d t w := by
  unfold charge pool
  by_cases hn : ∃ U, T.atLevel d U ∧ t ∈ U.times
  · obtain ⟨U, hu, ht⟩ := hn
    rw [T.atSlot_eq hu ht, T.atSlot_eq hu ht]
    exact (layer hu).last (state hu) T.f_pos T.seat_nonneg w hw t
  · rw [T.atSlot_zero hn, T.atSlot_zero hn]

theorem balance (d : ℕ) (t : ℚ) (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    T.charge d t w + T.pool (d+1) t w ≤ T.pool d t w + T.supplied d t w + T.a*w T.o := by
  by_cases hn : ∃ V, T.atLevel (d+1) V ∧ t ∈ V.times
  · obtain ⟨V, hv, ht⟩ := hn
    obtain ⟨U, hu, hc⟩ := level_next.mp hv
    have ht' := (child_step hc).times ht
    rw [T.supplied_eq w hu hc ht, charge, pool, pool, T.atSlot_eq hu ht',
      T.atSlot_eq hv ht, T.atSlot_eq hu ht', state_child hu hv hc]
    exact ((edge hu hc).transition (state hu) T.o T.f_pos T.seat_nonneg).choose_spec.2 t ht w hw
  · rw [pool, supplied, T.atSlot_zero hn, T.atSlot_zero hn]
    simpa using (T.charge_le d t w hw).trans
      (le_add_of_nonneg_right (mul_nonneg T.variation.le (hw T.o)))

theorem restore_levels (p : ℕ) {t : ℚ} (ht : t ∈ T.R.times)
    (w : δ → ℚ) (hw : ∀ d, 0 ≤ w d) :
    ∑ d ∈ range (p+1), T.charge d t w ≤ (∑ d ∈ range p, T.supplied d t w) +
      (((T.H.card:ℚ)+1)*T.F + p*T.a)*w T.o := by
  have hroot : T.pool 0 t w ≤ ((T.H.card:ℚ)+1)*T.F*w T.o := by
    have hr : T.atLevel 0 T.R := level_start.mpr rfl
    rw [pool, T.atSlot_eq hr ht]
    exact root_score T.o T.f_pos T.positive w hw
  have step (n : ℕ) :
      ∑ d ∈ range n, T.charge d t w + T.pool n t w ≤
        (∑ d ∈ range n, T.supplied d t w) + T.pool 0 t w + n*T.a*w T.o := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      push_cast
      linarith [T.balance n t w hw]
  rw [sum_range_succ]
  linarith [step p, T.charge_le p t w hw]

end System
end DSA.Sweep.Seats
