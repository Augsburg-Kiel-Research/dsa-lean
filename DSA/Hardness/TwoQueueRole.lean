/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompileCounts
public import DSA.Queue

@[expose] public section

/-!
## Queue order of the two-height test requests

A role has a fixed order on ranks respected by every change, including
the class changes. This orders both the start of a batch and its next
replacement. Between batches even the last replacement of the earlier
one finishes before the next change of the role begins.
-/

namespace DSA.Hardness

namespace Calendar

variable {m : ℕ} (C : Calendar m)

/-- The delays of two ranks can be compared in a fixed direction at
all replacements of a given role. Ties are allowed. -/
def Delays (a : Fin 4) (x y : Fin m) :=
  ∀ n, C.replace n a = true → C.delay n a x ≤ C.delay n a y

private theorem next_le (i j : C.Job) (role : C.role i = C.role j)
    (step : C.step i < C.step j) :
    C.death i ≤ C.time (C.step j) + C.delay (C.step j) (C.role j) (C.rank i) := by
  let r : C.Job := ⟨(j.val.1,j.val.2.1,C.rank i),j.property⟩
  have he : C.birth r ∈ C.ends i :=
    (C.mem_ends i).mpr (.inr ⟨r,⟨role.symm,rfl,step⟩,rfl⟩)
  exact Finset.min'_le _ _ he

private theorem after_step (i : C.Job) : C.time (C.step i+1) ≤ C.death i := by
  have e : C.death i ∈ C.ends i := Finset.min'_mem _ _
  rcases (C.mem_ends i).mp e with e | ⟨j,⟨_,_,later⟩,e⟩
  · rw [e]
    exact C.time_strict.monotone (Nat.succ_le_succ (C.step_le i))
  · rw [← e]
    exact (C.time_strict.monotone later).trans (C.birth_bounds j).1

private theorem batch_before {i j : C.Job} (role : C.role i = C.role j)
    (step : C.step i < C.step j) :
    C.tape.start i ≤ C.tape.start j ∧ C.tape.stop i ≤ C.tape.stop j := by
  have first := (C.birth_bounds i).2.le.trans
    ((C.time_strict.monotone step).trans (C.birth_bounds j).1)
  have last := C.next_le i j role step
  have hi := C.early (C.step j) (C.role j) (C.rank i)
  have endj := C.after_step j
  rw [C.time_succ] at endj
  exact ⟨first,last.trans ((Nat.add_le_add_left hi.le _).trans endj)⟩

private theorem within_batch {i j : C.Job} (role : C.role i = C.role j)
    (step : C.step i = C.step j) (delays : C.Delays (C.role i) (C.rank i) (C.rank j)) :
    C.tape.start i ≤ C.tape.start j ∧ C.tape.stop i ≤ C.tape.stop j := by
  constructor
  · have hr : C.replace (C.step i) (C.role i) = true := i.property
    change C.birth i ≤ C.birth j
    rw [birth, birth, ← step, ← role]
    exact Nat.add_le_add_left (delays _ hr) _
  · change C.death i ≤ C.death j
    have e : C.death j ∈ C.ends j := Finset.min'_mem _ _
    rcases (C.mem_ends j).mp e with e | ⟨r,⟨ra,rx,lt⟩,e⟩
    · rw [e]
      exact C.death_le i
    · have a := role.trans ra.symm
      have hr : C.replace (C.step r) (C.role r) = true := r.property
      rw [a] at delays
      rw [← e, birth, rx]
      exact (C.next_le i r a (step.trans_lt lt)).trans (Nat.add_le_add_left (delays _ hr) _)

theorem role_order (ord : ∀ a x y, C.Delays a x y ∨ C.Delays a y x)
    (i j : C.Job) (role : C.role i = C.role j) :
    (C.tape.start i ≤ C.tape.start j ∧ C.tape.stop i ≤ C.tape.stop j) ∨
    (C.tape.start j ≤ C.tape.start i ∧ C.tape.stop j ≤ C.tape.stop i) := by
  rcases lt_trichotomy (C.step i) (C.step j) with lt | eq | gt
  · exact .inl (C.batch_before role lt)
  · rcases ord (C.role i) (C.rank i) (C.rank j) with d | d
    · exact .inl (C.within_batch role eq d)
    · rw [role] at d
      exact .inr (C.within_batch role.symm eq.symm d)
  · exact .inr (C.batch_before role.symm gt)

/-- The short roles occupy the first four indices and the tall roles the
last four. Thus increasing indices join the lower heights first. -/
def queueTag (h : ℕ) (i : C.Job) : Fin 8 :=
  ⟨(C.role i).val + if C.tape.height i = h then 0 else 4, by split <;> omega⟩

theorem queue_role (h : ℕ) (i : C.Job) : (C.queueTag h i).val % 4 = (C.role i).val := by
  simp only [queueTag]
  split <;> omega

theorem queue_height {h : ℕ} (i : C.Job)
    (bounds : h ≤ C.tape.height i ∧ C.tape.height i ≤ h+1) :
    C.tape.height i = h + (C.queueTag h i).val / 4 := by
  simp only [queueTag]
  split <;> omega

theorem queue_compatible {h : ℕ} (ord : ∀ a x y, C.Delays a x y ∨ C.Delays a y x)
    (bounds : ∀ i, h ≤ C.tape.height i ∧ C.tape.height i ≤ h+1) :
    Queue.Compatible C.tape.input (C.queueTag h) := by
  intro i j eq
  have role := Fin.ext ((C.queue_role h i).symm.trans
    ((congrArg (fun t : Fin 8 => t.val % 4) eq).trans (C.queue_role h j)))
  constructor
  · rw [C.tape.integral, C.tape.integral, C.queue_height i (bounds i),
      C.queue_height j (bounds j), eq]
  · simp only [Prefix.input, Nat.cast_lt, Nat.cast_le]
    have := C.role_order ord i j role
    omega

end Calendar

namespace Two
open Tests (forward ordinary shift)
variable {m : ℕ} (l : List (Change m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)

/-- The ordinary rank order is refined enough for both types of change. -/
theorem delays (a : Fin 4) (x y : Fin m) (ho : ordinary a x ≤ ordinary a y) :
    (compile l q h hm hh).Delays a x y := by
  intro n hn
  by_cases lt : n < 17
  · simp [compile, lt]
  · have e : a = (action l (n-17)).role := by simpa [compile, lt] using hn
    simp only [compile, ite_eq_right lt, Change.delay, ← e]
    split
    · unfold ordinary at ho
      unfold shift Ranks.classCode
      split_ifs at * <;> omega
    · exact ho

theorem delays_total (a : Fin 4) (x y : Fin m) :
    (compile l q h hm hh).Delays a x y ∨ (compile l q h hm hh).Delays a y x :=
  (le_total (ordinary a x) (ordinary a y)).imp
    (delays l q h hm hh a x y) (delays l q h hm hh a y x)

theorem same_role (i j : (compile l q h hm hh).Job)
    (role : (compile l q h hm hh).role i = (compile l q h hm hh).role j) :
    let S := (compile l q h hm hh).tape
    (S.start i ≤ S.start j ∧ S.stop i ≤ S.stop j) ∨
    (S.start j ≤ S.start i ∧ S.stop j ≤ S.stop i) :=
  (compile l q h hm hh).role_order (delays_total l q h hm hh) i j role

theorem queues (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h) :
    let C := compile (steps G) q h hm hh
    Queue.Compatible C.tape.input (C.queueTag h) :=
  (compile (steps G) q h hm hh).queue_compatible
    (delays_total _ _ _ _ _) (compile_bounds G q h hm hh)

end Two
end DSA.Hardness
