/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawState

@[expose] public section

/-!
# The most recent draw of a row

The source is chosen using only deterministic data. At that step
availability and the new threshold precede the choice of the fresh
index. All intermediate steps in this row are continuations.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ) (r : RowId D) (d : ℕ)

def stopsHere : Prop := T.hasCopy d t ∧
  (d = 0 ∨ ¬T.busy y d (T.copyAt d t) (T.period d t r))

noncomputable def coinAt (T : Trial X D H) (z : Coins ι D) (t : ℚ) (r : RowId D) (d : ℕ) :=
  z d (T.copyAt d t) r (T.period d t r)

noncomputable def lastDraw : ℕ := by
  classical
  exact ((range (d+1)).filter fun i => T.stopsHere y t r i).sup id

theorem lastDraw_le : T.lastDraw y t r d ≤ d := by
  classical
  exact Finset.sup_le fun i hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

variable {T y t r d} {s : ℕ} {x : T.Atom y}

theorem first_stop (ht : t ∈ T.root.times) (y : ι → ℚ) (r : RowId D) : T.stopsHere y t r 0 :=
  ⟨⟨T.root,level_start.mpr rfl,ht⟩,Or.inl rfl⟩

theorem lastDraw_stops (ht : t ∈ T.root.times) (y : ι → ℚ) (r : RowId D) (d : ℕ) :
    T.stopsHere y t r (T.lastDraw y t r d) := by
  classical
  let S := (range (d+1)).filter fun i => T.stopsHere y t r i
  have hn : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),first_stop ht y r⟩⟩
  have he : T.lastDraw y t r d = S.max' hn :=
    le_antisymm (Finset.sup_le fun i hi => le_max' S i hi) (le_sup (f := id) (max'_mem S hn))
  rw [he]
  exact (mem_filter.mp (max'_mem S hn)).2

theorem continued (hs : T.lastDraw y t r d < s) (hd : s ≤ d) : ¬T.stopsHere y t r s := by
  classical
  intro h
  exact hs.not_ge (le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hd),h⟩))

theorem stop_coin (hs : T.stopsHere y t r d) :
    T.schedule y z d t r = some (T.period d t r,T.coinAt z t r d) := by
  classical
  simp only [schedule,decision,hs.1,hs.2,ite_true,coinAt]

theorem no_coin (hs : ¬T.stopsHere y t r d) :
    T.schedule y z d t r = none := by
  classical
  by_cases hh : T.hasCopy d t
  · simp [schedule,decision,hh, show ¬ (d = 0 ∨ ¬ T.busy y d (T.copyAt d t) (T.period d t r))
        from fun h => hs ⟨hh,h⟩]
  simp [schedule,hh]

theorem continued_eq (hx : (T.mesh y).rowId x = r)
    (hs : T.lastDraw y t r d = s) :
    (T.gridState y z t (d+1)).value x = (T.gridState y z t (s+1)).value x := by
  have he : s ≤ d := hs ▸ T.lastDraw_le y t r d
  suffices hh : ∀ i ≥ s, i ≤ d →
      (T.gridState y z t (i+1)).value x = (T.gridState y z t (s+1)).value x from
    hh d he le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ i hi ih =>
    intro hd
    rw [gridState_act,action,hx,no_coin z (continued (by omega : T.lastDraw y t r d < i+1) hd)]
    exact ih (by omega)

theorem index_renewed {b : Status D} {k : ℕ} {u : Raw D} (h : ¬(b.renew k u).frozen) :
    (b.renew k u).index = Draw.draw u (b.renew k u).point.level := by
  have hh : max b.threshold k ≤ b.index.val :=
    le_of_not_gt fun hl => h (Status.index_frozen u hl).2
  have hp := Status.index_active u hh
  rw [Status.point,dite_eq_left hp,Point.level]
  simp only [Status.renew,hh,↓reduceDIte]

theorem own_draw (ht : t ∈ T.root.times) (hx : (T.mesh y).rowId x = r)
    (hs : T.lastDraw y t r d = s)
    (ha : ¬ ((T.gridState y z t (d+1)).value x).frozen) :
    ((T.gridState y z t (d+1)).value x).index =
      Draw.draw (T.coinAt z t r s) ((T.gridState y z t (d+1)).value x).point.level := by
  have h := lastDraw_stops ht y r d
  rw [hs] at h
  rw [continued_eq z hx hs,gridState_act,action,hx,stop_coin z h] at ha ⊢
  exact index_renewed ha

theorem point_known {z z' : Coins ι D} (hx : (T.mesh y).rowId x = r)
    (hs : T.lastDraw y t r d = s) (he : Before s z z') :
    ((T.gridState y z t (d+1)).value x).point =
      ((T.gridState y z' t (d+1)).value x).point := by
  rw [continued_eq z hx hs,continued_eq z' hx hs,point_prior he]

end DSA.Parameters.Trial
