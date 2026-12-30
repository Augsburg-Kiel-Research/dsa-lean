/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawTree

@[expose] public section

/-!
# State before each draw

A prefix of length d ends just before processing depth d. The threshold
and the decision to freeze at d are independent of its fresh coin.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ) (d : ℕ)

noncomputable def prefixFrames := (List.range d).map fun i => T.frame y z i t

noncomputable def gridState := T.lastState y (T.blank y) (T.prefixFrames y z t d)

theorem lastState_append (a : T.State y) (fs gs : List (Frame D)) :
    T.lastState y a (fs ++ gs) = T.lastState y (T.lastState y a fs) gs := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih => rw [List.cons_append,lastState,lastState,ih]

theorem gridState_zero : T.gridState y z t 0 = T.blank y := rfl

theorem gridState_succ : T.gridState y z t (d+1) =
    T.advance y d (T.schedule y z d t) (T.gridState y z t d) := by
  rw [gridState,prefixFrames,List.range_succ,List.map_append,lastState_append]
  rfl

theorem gridState_final :
    T.gridState y z t (stages D) = Witness.finalGrid T y z t := rfl

theorem gridState_act (x : T.Atom y) :
    (T.gridState y z t (d+1)).value x =
      ((T.gridState y z t d).value x).act (T.action y d (T.schedule y z d t) x) := by
  rw [gridState_succ,advance_value]

theorem gridState_mono (x : T.Atom y) :
    Monotone fun i => ((T.gridState y z t i).value x).point.level := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [gridState_act,Status.motion]
  exact Point.level_mono (Status.index_le _) (Status.cutoff_ge _ _)

variable {T y z t d} {z' : Coins ι D} {s : ℚ} {q : Ranked ι}

theorem agrees_rank (hq : q ∈ T.rankedAt T.root t) (y : ι → ℚ) (z : Coins ι D) :
    T.Agrees y q.label (Witness.finalGrid T y z t) (T.gridState y z t (q.depth+1)) := by
  obtain ⟨fs,he,ht⟩ := split_route T y z t (ranked_valid hq).1.1
  rw [Witness.finalGrid,he,lastState_append,lastState,gridState,prefixFrames,
    List.range_succ,List.map_append,lastState_append]
  exact later_agrees _ hq ht

theorem gridState_prior (he : Before d z z') (T : Trial X D H) (y : ι → ℚ) (t : ℚ) :
    T.gridState y z t d = T.gridState y z' t d := by
  have hf (i : ℕ) (hi : i ∈ List.range d) : T.frame y z i t = T.frame y z' i t := by
    have hh : T.schedule y z i t = T.schedule y z' i t := by
      unfold schedule decision
      simp only [he i (List.mem_range.mp hi)]
    unfold frame
    congr
  rw [gridState,gridState,prefixFrames,prefixFrames,List.map_congr_left hf]

theorem point_prior (he : Before d z z') (t : ℚ) (x : T.Atom y) :
    ((T.gridState y z t (d+1)).value x).point =
      ((T.gridState y z' t (d+1)).value x).point := by
  classical
  rw [gridState_act,gridState_act,gridState_prior he,Status.motion,Status.motion]
  congr 1
  unfold action schedule decision
  split_ifs <;> simp only [Status.next,Status.act,Status.threshold_renew]

end DSA.Parameters.Trial
