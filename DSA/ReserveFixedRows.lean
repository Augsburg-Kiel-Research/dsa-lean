/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTreePeriods

/-!
# Locality of transfers and preservation of earlier envelopes

Only the decision in the home row can affect a request touching a used
gap. At every later rank, the active envelope itself belongs to the
earlier masks at every level, so no later draw changes any of its cells.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {q : Ranked ι} {a : T.State y}
    {σ τ : Stops D} {t : ℚ} {d : ℕ} {x : T.Atom y}

theorem candidate_local {b : T.GapKey y} (hc : T.candidate y d σ a q b)
    (hs : ∀ x ∈ T.strip y q.label, σ ((T.mesh y).rowId x) = τ ((T.mesh y).rowId x)) :
    T.candidate y d τ a q b := by
  obtain ⟨⟨P,z,w,hw,hσ,hg,he,hu,hi⟩,hx⟩ := hc
  refine ⟨⟨P,z,w,hw,?_,hg,he,hu,hi⟩,hx⟩
  obtain ⟨x,hx,hxg⟩ := hx
  rw [chosen_row hg hw hxg,← hs x hx,chosen_row hg hxg hw,hσ]

theorem claim_local (d : ℕ) (a : T.State y)
    (hs : ∀ x ∈ T.strip y q.label, σ ((T.mesh y).rowId x) = τ ((T.mesh y).rowId x)) :
    T.claim y d σ a q = T.claim y d τ a q := by
  unfold claim
  apply congrArg pick
  exact funext fun _ => propext ⟨fun h => candidate_local h hs,
    fun h => candidate_local h (fun x hx => (hs x hx).symm)⟩

theorem advance_local (d : ℕ) (a : T.State y)
    (hs : σ ((T.mesh y).rowId x) = τ ((T.mesh y).rowId x)) :
    (T.advance y d σ a).value x = (T.advance y d τ a).value x := by
  rw [advance_value,advance_value,action,action,hs]

theorem advance_earlier (a : T.State y) (ht : σ.covers t) (hx : T.previous y d t x) :
    ((T.advance y d σ a).value x).index = (a.value x).index := by
  rw [advance_value,action]
  cases he : σ ((T.mesh y).rowId x) with
  | none => rfl
  | some p =>
    obtain ⟨P,z⟩ := p
    let B := T.selection y d P
    have hm : B.marked (a.value x).index x :=
      Or.inl ⟨x,⟨t,ht _ _ _ he,hx⟩,rfl⟩
    have hl := (B.mask.high_iff _ _).mpr ((B.covered _ _).mpr hm)
    exact (Status.index_frozen z (hl.trans_le (le_max_right (a.value x).threshold _))).1

theorem later_agrees (a : T.State y) {fs : List (Frame D)}
    (hq : q ∈ T.rankedAt T.root t)
    (hl : ∀ f ∈ fs, q.depth < f.depth ∧ t ∈ f.times) :
    T.Agrees y q.label (T.lastState y a fs) a := by
  induction fs generalizing a with
  | nil => exact fun _ _ => rfl
  | cons f fs ih =>
    rw [lastState]
    obtain ⟨hd,ht⟩ := hl f (by simp)
    exact fun x hx => (ih _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)) x hx).trans
      (advance_earlier a (f.covers _ ht) ⟨q,hq,hd,hx⟩)

theorem later_remain (a : T.State y) (keep : Ranked ι → Bool) {fs : List (Frame D)}
    (hl : ∀ f ∈ fs, q.depth < f.depth) : T.survivors y a keep fs q = keep q := by
  induction fs generalizing a keep with
  | nil => rfl
  | cons f fs ih =>
    rw [survivors,ih _ _ (fun g hg => hl g (List.mem_cons_of_mem _ hg))]
    simp [remain,send,not_le.mpr (hl f (by simp))]

theorem Witness.later_zero (h : T.Witness y) (a : T.State y) (keep : Ranked ι → Bool)
    {fs : List (Frame D)} (hl : ∀ f ∈ fs, q.depth < f.depth)
    (L : Witness.Balance D) (c : Address.Shared D) : h.weightAt a keep fs L q c = 0 := by
  induction fs generalizing a keep L with
  | nil => rfl
  | cons f fs ih =>
    rw [weightAt,ih _ _ (fun g hg => hl g (List.mem_cons_of_mem _ hg))]
    simp [send,not_le.mpr (hl f (by simp))]

end DSA.Parameters.Trial
