/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeCuts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace DSA.Time
open Finset
variable {ι : Type} (X : Instance ι)

/-- Except for the first unit met by a request, every unit it meets
contributes a distinct mark in its lifetime. -/
theorem short_span {M : Finset ℚ} {i : ι} (h : ¬ Long X M i)
    (U : Finset ℚ) (touch : ∀ s ∈ U, ∃ t, InUnit M s t ∧ X.Active i t) :
    U.card ≤ 3 := by
  by_cases hu : U.Nonempty
  · let r := U.min' hu
    have hr : r ∈ U := min'_mem U hu
    obtain ⟨t,ht,hit⟩ := touch r hr
    have sub : U.erase r ⊆ hits X M i := by
      intro s hs
      obtain ⟨u,hu,hiu⟩ := touch s (mem_of_mem_erase hs)
      have ht' := ht.2.2 s hu.1 (min'_lt_of_mem_erase_min' U _ hs)
      exact mem_filter.mpr ⟨hu.1, active_between X hit hiu ht'.le hu.2.1⟩
    have le := card_le_card sub
    rw [card_erase_of_mem hr] at le
    unfold Long at h
    omega
  · simp [not_nonempty_iff_eq_empty.mp hu]

/-- A lifetime extending beyond a descendant contains an endpoint of
that descendant, provided the extension is to one side of it. -/
theorem endpoint {V : Finset ℚ} (hv : V.Nonempty) {i : ι}
    (touch : ∃ t ∈ V, X.Active i t)
    (outside : ∃ r, X.Active i r ∧ (r ≤ V.min' hv ∨ V.max' hv ≤ r)) :
    X.Active i (V.min' hv) ∨ X.Active i (V.max' hv) := by
  obtain ⟨t,ht,hit⟩ := touch
  obtain ⟨r,hir,hl|hr⟩ := outside
  · exact Or.inl (active_between X hir hit hl (min'_le _ _ ht))
  · exact Or.inr (active_between X hit hir (le_max' _ _ ht) hr)

/-- A node's active width. -/
def load (A : Finset ι) (t : ℚ) := width X (A.filter fun i => X.Active i t)

variable {X} {A B : Finset ι} {S V M : Finset ℚ} {α : ℚ}

/-- A transition need not pass every possible request. Cutting at
additional positions can only increase the amount removed. -/
structure Step (X : Instance ι) (α : ℚ) (S : Finset ℚ) (A : Finset ι)
    (V : Finset ℚ) (B : Finset ι) : Prop where
  times : V ⊆ S
  labels : B ⊆ A
  marked : ∃ M, Marked X A α S M ∧ (∀ t ∈ V, t ∉ M) ∧
    (∀ i ∈ B, ∀ m ∈ M, ¬X.Active i m)

theorem Step.drop (h : Step X α S A V B) {t : ℚ} (ht : t ∈ V) :
    load X B t + α ≤ load X A t := by
  classical
  obtain ⟨M, hm, gap, avoid⟩ := h.marked
  obtain ⟨s, hs, hp⟩ := hm.cover t (h.times ht)
  have both := hp.resolve_left (fun e => gap t ht (e ▸ hs.1))
  let C := B.filter fun i => X.Active i t
  have dis : Disjoint C (shared X A s t) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact avoid i (mem_filter.mp hi).1 s hs.1 (mem_filter.mp hj).2.1
  have sub : C ∪ shared X A s t ⊆ A.filter fun i => X.Active i t := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact filter_subset_filter _ h.labels hi
    · exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
  have he := width_mono X sub
  rw [width, sum_union dis] at he
  exact (add_le_add_right both (load X B t)).trans he

/-- All root-to-node paths, including nodes with no surviving jobs. -/
inductive Path (X : Instance ι) (α : ℚ) (root : Finset ℚ) (jobs : Finset ι) :
    ℕ → Finset ℚ → Finset ι → Prop
  | start : Path X α root jobs 0 root jobs
  | child {d S A V B} : Path X α root jobs d S A → Step X α S A V B →
      Path X α root jobs (d+1) V B

variable {root : Finset ℚ} {jobs : Finset ι} {d : ℕ}

theorem Path.remaining (h : Path X α root jobs d S A) {t : ℚ} (ht : t ∈ S) :
    load X A t + d * α ≤ load X jobs t := by
  induction h with
  | start => simp
  | child path step ih =>
    have prev := ih (step.times ht)
    push_cast
    linarith [step.drop ht]

theorem Path.exhausted {p : ℕ} (hp : 0 < p) (h : Path X (1/p) root jobs p S A)
    (capacity : ∀ t, load X jobs t ≤ 1) (inside : ∀ i ∈ A, ∃ t ∈ S, X.Active i t) :
    A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨t,ht,hact⟩ := inside i hi
  have le := (h.remaining ht).trans (capacity t)
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  rw [mul_one_div_cancel hp'.ne'] at le
  have pos : 0 < load X A t := (X.pos i).trans_le
    (single_le_sum (f := X.height) (fun j _ => (X.pos j).le) (mem_filter.mpr ⟨hi,hact⟩))
  linarith

end DSA.Time
