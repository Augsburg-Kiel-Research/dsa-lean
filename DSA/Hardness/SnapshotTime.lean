/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Snapshot

@[expose] public section

/-!
# Active jobs at checkpoints and within a replacement

For every role and rank, the latest replacement is the unique job
present at the checkpoint. Inside the next step this job survives
exactly until the new job arrives. Half-open intervals assign the
arrival slot itself to the replacement.
-/

namespace DSA.Hardness.Calendar

variable {m : ℕ} (C : Calendar m)

private theorem one_active {t : ℕ} {i j : C.Job} (hi : C.tape.Active i t)
    (hj : C.tape.Active j t) (ha : C.role i = C.role j) (hx : C.rank i = C.rank j) :
    i = j := by
  rcases lt_trichotomy (C.step i) (C.step j) with lt | eq | gt
  · exact (not_lt_of_ge hj.1 (((C.active_iff i t).mp hi).2.2 j ha.symm hx.symm lt)).elim
  · exact Subtype.ext (Prod.ext (Fin.ext eq) (Prod.ext ha hx))
  · exact (not_lt_of_ge hi.1 (((C.active_iff j t).mp hj).2.2 i ha hx gt)).elim

private theorem next_step {n : ℕ} {a : Fin 4} {x : Fin m} {i : C.Job}
    (ha : C.role i = a) (hs : C.step (C.current n a x) < C.step i) : n < C.step i := by
  have hr : C.replace (C.step i) a = true := by rw [← ha]; exact i.property
  by_contra! h
  exact (not_lt_of_ge (C.step_current_max n a x h (C.step_le i) hr)) hs

theorem current_live (n : ℕ) (hn : n ≤ C.last) (a : Fin 4) (x : Fin m) :
    C.tape.Active (C.current n a x) (C.checkpoint n) := by
  have hc : C.checkpoint n < C.time (n+1) := by rw [← C.checkpoint_succ]; omega
  apply (C.active_iff _ _).mpr
  refine ⟨hc.trans_le (C.time_strict.monotone (Nat.succ_le_succ hn)), ?_, ?_⟩
  · have hs := (C.start_bounds (C.current n a x)).2.trans_le
      (C.time_strict.monotone (Nat.succ_le_succ (C.step_current_le n a x)))
    rw [← C.checkpoint_succ n] at hs
    exact Nat.le_of_lt_succ hs
  · intro j hj _ hs
    rw [C.role_current] at hj
    exact hc.trans_le ((C.time_strict.monotone (C.next_step hj hs)).trans
      (C.start_bounds j).1)

theorem current_unique (n : ℕ) (hn : n ≤ C.last) (i : C.Job)
    (hi : C.tape.Active i (C.checkpoint n)) :
    i = C.current n (C.role i) (C.rank i) :=
  C.one_active hi (C.current_live n hn _ _) (C.role_current _ _ _).symm
    (C.rank_current _ _ _).symm

theorem checkpoint_active_iff (n : ℕ) (hn : n ≤ C.last) (i : C.Job) :
    C.tape.Active i (C.checkpoint n) ↔ i = C.current n (C.role i) (C.rank i) := by
  refine ⟨C.current_unique n hn i, fun e => ?_⟩
  exact e.symm ▸ C.current_live n hn (C.role i) (C.rank i)

/-- The active job at offset d of step n+1. -/
def during (n d : ℕ) (a : Fin 4) (x : Fin m) : C.Job :=
  if C.replace (n+1) a = true ∧ C.delay (n+1) a x ≤ d then
    C.current (n+1) a x
  else C.current n a x

@[simp] theorem role_during (n d : ℕ) (a : Fin 4) (x : Fin m) :
    C.role (C.during n d a x) = a := by
  unfold during
  split <;> exact C.role_current _ _ _

@[simp] theorem rank_during (n d : ℕ) (a : Fin 4) (x : Fin m) :
    C.rank (C.during n d a x) = x := by
  unfold during
  split <;> exact C.rank_current _ _ _

theorem during_injective (n d : ℕ) :
    Function.Injective (fun p : Fin 4 × Fin m => C.during n d p.1 p.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  exact Prod.ext (by simpa using congrArg C.role h) (by simpa using congrArg C.rank h)

theorem during_live (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1))
    (a : Fin 4) (x : Fin m) :
    C.tape.Active (C.during n d a x) (C.time (n+1) + d) := by
  have ht : C.time (n+1) + d < C.time (n+1+1) := by
    rw [C.time_succ (n+1)]
    omega
  have later (j : C.Job) (hj : n+1 < C.step j) :
      C.time (n+1) + d < C.tape.start j :=
    ht.trans_le ((C.time_strict.monotone hj).trans (C.start_bounds j).1)
  apply (C.active_iff _ _).mpr
  refine ⟨ht.trans_le (C.time_strict.monotone (Nat.succ_le_succ hn)), ?_⟩
  unfold during
  split
  · rename_i h
    constructor
    · change C.birth _ ≤ _
      rw [birth, C.current_eq _ hn _ _ h.1, C.role_current, C.rank_current]
      exact Nat.add_le_add_left h.2 _
    · intro j ha _ hs
      rw [C.role_current] at ha
      exact later j (C.next_step ha hs)
  · rename_i h
    constructor
    · have hstart := (C.current_live n (by omega) a x).1
      have := C.checkpoint_succ n
      omega
    · intro j ha hx hs
      rw [C.role_current] at ha
      rw [C.rank_current] at hx
      have hle : n+1 ≤ C.step j := C.next_step ha hs
      rcases hle.eq_or_lt with he | hl
      · have hr : C.replace (n+1) a = true := by rw [he, ← ha]; exact j.property
        have hdelay : d < C.delay (n+1) a x := lt_of_not_ge (fun e => h ⟨hr,e⟩)
        change _ < C.birth j
        rw [birth, ← he, ha, hx]
        exact Nat.add_lt_add_left hdelay _
      · exact later j hl

theorem during_iff (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1))
    (i : C.Job) : C.tape.Active i (C.time (n+1) + d) ↔
      i = C.during n d (C.role i) (C.rank i) := by
  have live := C.during_live n hn d hd (C.role i) (C.rank i)
  refine ⟨fun hi => C.one_active hi live (C.role_during _ _ _ _).symm
    (C.rank_during _ _ _ _).symm, fun h => ?_⟩
  exact h.symm ▸ live

end DSA.Hardness.Calendar
