/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectLabels
public import DSA.SweepBoxes
public import DSA.BoxCompress

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The fractional destination map is defined on the original instance.
Only its restriction to tiny jobs contributes to the transferred load. -/

open Box.Availability
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}

namespace Menu
variable (M : Menu P Q)

def roomGain (k : ℕ) (i : ι) (d : Label p) :=
  ∑ e ∈ rooms (M.entries k), if M.label k e = d then e.gain i else 0

def share (i : ι) (d : Label p) :=
  M.roomGain (P.index i) i d +
    if d = none then X.height i - served (rooms (M.entries (P.index i))) i else 0

theorem roomGain_nonneg (k : ℕ) (i : ι) (d : Label p) : 0 ≤ M.roomGain k i d := by
  refine sum_nonneg fun e he => ?_
  split
  · exact ((M.plan k).good e (mem_filter.mp he).1).nonneg i
  exact le_rfl

theorem roomGain_total (k : ℕ) (i : ι) :
    ∑ d, M.roomGain k i d = served (rooms (M.entries k)) i := by
  unfold roomGain
  rw [sum_comm]
  simp [served]

theorem roomGain_some {d : Label p} (h : 0 < M.roomGain k i d) :
    ∃ e ∈ rooms (M.entries k), M.label k e = d ∧ 0 < e.gain i := by
  by_contra! hh
  refine h.not_ge (sum_nonpos fun e he => ?_)
  split
  next hd => exact hh _ he hd
  exact le_rfl

theorem roomGain_unique (he : e ∈ rooms (M.entries k)) (i : ι) :
    M.roomGain k i (M.label k e) = e.gain i := by
  rw [roomGain,sum_eq_single_of_mem e he,ite_eq_left rfl]
  intro f hf hn
  exact ite_eq_right (fun h => hn (M.label_inj hf he h))

theorem roomGain_live (hi : X.Active i t) (hk : P.part t ≠ k) (d : Label p) :
    M.roomGain k i d = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (M.roomGain_nonneg _ _ _)
  intro h
  obtain ⟨e,he,_,hg⟩ := M.roomGain_some h
  exact hk (M.stays (M.shared_small he hg) (mem_filter.mp he).1 hg hi)

theorem share_live (hi : X.Active i t) (he : e ∈ rooms (M.entries (P.part t))) :
    M.share i (M.label (P.part t) e) = e.gain i := by
  rw [share,ite_eq_right (M.label_ne he),add_zero]
  by_cases hk : P.part t = P.index i
  · rw [← hk]
    exact M.roomGain_unique he _
  rw [M.roomGain_live hi hk]
  refine le_antisymm (((M.plan _).good e (mem_filter.mp he).1).nonneg i)
    (le_of_not_gt ?_)
  intro h
  exact hk (M.restrict (M.shared_small he h) (mem_filter.mp he).1 h).2.symm

theorem room_le (k : ℕ) (i : ι) : served (rooms (M.entries k)) i ≤ X.height i :=
  le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he _ =>
    ((M.plan k).good e he).nonneg i)) (M.served_le _ _)

theorem allocation : Allocation X M.allowed M.share := by
  refine ⟨?_,?_,?_⟩
  · intro i d
    unfold share
    refine add_nonneg (M.roomGain_nonneg _ _ _) ?_
    split
    · exact sub_nonneg.mpr (M.room_le _ _)
    exact le_rfl
  · intro i
    unfold share
    rw [sum_add_distrib,M.roomGain_total]
    simp
  intro i d hd t ht
  by_cases hh : d = none
  · exact .inl hh
  rw [share,ite_eq_right hh,add_zero] at hd
  obtain ⟨e,he,hd',hg⟩ := M.roomGain_some
    (lt_of_le_of_ne (M.roomGain_nonneg _ _ _) (Ne.symm hd))
  have hk := M.stays (M.shared_small he hg) (mem_filter.mp he).1 hg ht
  right
  rw [hk]
  exact ⟨e,he,hd',i,ht,hg⟩

theorem all_tiny (hi : X.height i ≤ p.h) (k : ℕ) :
    served (rooms (M.entries k)) i = served (M.entries k) i := by
  refine sum_subset (filter_subset _ _) ?_
  intro e he hn
  exact M.private_zero he (fun hg => hn (mem_filter.mpr ⟨he,hg⟩)) hi

theorem overflow_share (hi : X.height i ≤ p.h) (ht : X.Active i t) :
    M.share i none = X.height i - served (M.entries (P.part t)) i := by
  have he : M.roomGain (P.index i) i none = 0 := by
    refine sum_eq_zero fun e he => ite_eq_right (M.label_ne he)
  rw [share,he,zero_add,ite_eq_left rfl,M.all_tiny hi]
  by_cases hk : P.part t = P.index i
  · rw [hk]
  have hz (k : ℕ) :
      served (M.entries k) i = 0 := by
    refine sum_eq_zero fun e he => le_antisymm (le_of_not_gt ?_)
      (((M.plan k).good e he).nonneg i)
    intro hg
    have h := hi.trans p.hη
    exact hk ((M.stays h he hg ht).trans (M.restrict h he hg).2.symm)
  rw [hz,hz]

end Menu

end
end DSA.Project
