/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Wire
public import DSA.Hardness.Calendar

@[expose] public section

namespace DSA.Hardness.Wire
open Finset

/-- A step lasts a positive number of slots. It either keeps the
old request or replaces it after the specified delay. -/
abbrev Pulse := ℕ × Bool × ℕ × ℕ

namespace Pulse

def atStep (w : List Pulse) (n : ℕ) := w.getD n (1,false,0,0)
def fires (w : List Pulse) (n : ℕ) := (atStep w n).2.1
def time (w : List Pulse) (n : ℕ) :=
  ((List.range n).map fun i => (atStep w i).1).sum
def born (w : List Pulse) (n : ℕ) := time w n + (atStep w n).2.2.1
def future (w : List Pulse) (n : ℕ) :=
  (List.range w.length).filter (fun j => decide (n < j) && fires w j)
def stop (w : List Pulse) (n : ℕ) :=
  ((future w n).map (born w)).headD (time w w.length)
def emit (w : List Pulse) (n : ℕ) : Job := (born w n, stop w n, (atStep w n).2.2.2)
def line (w : List Pulse) : List Job := ((List.range w.length).filter (fires w)).map (emit w)

end Pulse

variable {m : ℕ} (C : Calendar m) (w : ℕ → ℕ → List Pulse)

structure Faithful : Prop where
  length : ∀ a : Fin 4, ∀ x : Fin m, (w a.val x.val).length = C.last+1
  data : ∀ a : Fin 4, ∀ x : Fin m, ∀ n ≤ C.last, Pulse.atStep (w a.val x.val) n =
    (C.span n,C.replace n a,C.delay n a x,C.height n a x)

namespace Faithful
variable {C w} (F : Faithful C w)
include F

theorem time (a : Fin 4) (x : Fin m) (n : ℕ) (hn : n ≤ C.last+1) :
    Pulse.time (w a.val x.val) n = C.time n := by
  induction n with
  | zero => simp [Pulse.time,Calendar.time]
  | succ n ih =>
    rw [C.time_succ,← ih (by omega)]
    unfold Pulse.time
    rw [List.range_succ,List.map_append,List.sum_append]
    simp [F.data a x n (by omega)]

theorem born (i : C.Job) :
    Pulse.born (w (C.role i).val (C.rank i).val) (C.step i) = C.birth i := by
  rw [Pulse.born,F.time _ _ _ ((C.step_le i).trans (Nat.le_succ _)),F.data _ _ _ (C.step_le i)]
  rfl

theorem future (i : C.Job) (n : ℕ) :
    n ∈ Pulse.future (w (C.role i).val (C.rank i).val) (C.step i) ↔
      ∃ j : C.Job, (C.role j = C.role i ∧ C.rank j = C.rank i ∧ C.step i < C.step j) ∧
        C.step j = n := by
  simp only [Pulse.future,List.mem_filter,List.mem_range,F.length,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,lt,e⟩
    rw [Pulse.fires,F.data _ _ _ (Nat.le_of_lt_succ le)] at e
    exact ⟨⟨(⟨n,le⟩,C.role i,C.rank i),e⟩,⟨rfl,rfl,lt⟩,rfl⟩
  · rintro ⟨j,⟨hr,hx,lt⟩,rfl⟩
    refine ⟨j.val.1.isLt,lt,?_⟩
    rw [Pulse.fires,F.data _ _ _ (C.step_le j),← hr]
    exact j.property

theorem stop (i : C.Job) :
    Pulse.stop (w (C.role i).val (C.rank i).val) (C.step i) = C.death i := by
  let W := w (C.role i).val (C.rank i).val
  have hd : C.death i ∈ C.ends i := min'_mem _ _
  change ((Pulse.future W (C.step i)).map (Pulse.born W)).headD (Pulse.time W W.length) = _
  have mem (j : C.Job) (e : C.role j = C.role i ∧ C.rank j = C.rank i ∧ C.step i < C.step j) :
      C.step j ∈ Pulse.future W (C.step i) := (F.future i _).mpr ⟨j,e,rfl⟩
  have total : Pulse.time W W.length = C.time (C.last+1) := by
    unfold W
    rw [F.length,F.time _ _ _ le_rfl]
  cases e : Pulse.future W (C.step i) with
  | nil =>
    rw [total]
    change C.time _ = _
    rcases (C.mem_ends i).mp hd with he | ⟨j,hj,_⟩
    · exact he.symm
    · have h := mem j hj
      rw [e] at h
      contradiction
  | cons n rest =>
    have first : n ∈ Pulse.future W (C.step i) := by rw [e]; exact List.mem_cons_self
    obtain ⟨j,hj,rfl⟩ := (F.future i n).mp first
    change Pulse.born W (C.step j) = _
    have hb := F.born j
    rw [hj.1,hj.2.1] at hb
    refine hb.trans (le_antisymm ?_ (min'_le _ _ ((C.mem_ends i).mpr (.inr ⟨j,hj,rfl⟩))))
    rcases (C.mem_ends i).mp hd with he | ⟨k,hk,hb'⟩
    · rw [he]
      exact (C.birth_bounds j).2.le.trans (C.time_strict.monotone (Nat.succ_le_succ (C.step_le j)))
    · have sorted : (Pulse.future W (C.step i)).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      have h := mem k hk
      rw [e] at sorted h
      rw [← hb']
      rcases List.mem_cons.mp h with eq|lt
      · unfold Calendar.birth
        rw [eq,hj.1,hj.2.1,hk.1,hk.2.1]
      · have lt := (List.pairwise_cons.mp sorted).1 _ lt
        exact (C.birth_bounds j).2.le.trans ((C.time_strict.monotone lt).trans (C.birth_bounds k).1)

theorem emit (i : C.Job) :
    Pulse.emit (w (C.role i).val (C.rank i).val) (C.step i) = job C.tape i := by
  rw [Pulse.emit,F.born,F.stop,F.data _ _ _ (C.step_le i)]
  rfl

end Faithful
end DSA.Hardness.Wire
