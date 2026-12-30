/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Checkpoints

@[expose] public section

/-!
# Compiling the testing calendar into timed requests

Step zero creates all four roles. A replacement at a later step creates
one request per rank, each at its specified offset within that step.
An old request ends exactly when the same role and rank next arrive,
or at the end of the calendar if there is no such arrival.
-/

namespace DSA.Hardness
open Finset

structure Calendar (m : ℕ) where
  last : ℕ
  span : ℕ → ℕ
  replace : ℕ → Fin 4 → Bool
  delay : ℕ → Fin 4 → Fin m → ℕ
  height : ℕ → Fin 4 → Fin m → ℕ
  duration : ∀ n, 0 < span n
  initial : ∀ a, replace 0 a = true
  instant : span 0 = 1
  early : ∀ n a x, delay n a x < span n
  pos : ∀ n a x, 0 < height n a x

namespace Calendar

variable {m : ℕ} (C : Calendar m)

def time (n : ℕ) := ∑ j ∈ range n, C.span j

def checkpoint (n : ℕ) := C.time (n+1)-1

abbrev Job := {i : Fin (C.last+1) × Fin 4 × Fin m // C.replace i.1.val i.2.1 = true}

def step (i : C.Job) := i.val.1.val
def role (i : C.Job) := i.val.2.1
def rank (i : C.Job) := i.val.2.2

def birth (i : C.Job) := C.time (C.step i) + C.delay (C.step i) (C.role i) (C.rank i)

theorem time_succ (n : ℕ) : C.time (n+1) = C.time n + C.span n :=
  sum_range_succ _ _

theorem time_strict : StrictMono C.time := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [time_succ]
  exact Nat.lt_add_of_pos_right (C.duration n)

theorem step_le (i : C.Job) : C.step i ≤ C.last := Nat.le_of_lt_succ i.val.1.isLt

theorem birth_bounds (i : C.Job) :
    C.time (C.step i) ≤ C.birth i ∧ C.birth i < C.time (C.step i+1) := by
  rw [time_succ, birth]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (C.early _ _ _) _⟩

def ends (i : C.Job) : Finset ℕ :=
  insert (C.time (C.last+1)) ((univ.filter (fun j : C.Job =>
    C.role j = C.role i ∧ C.rank j = C.rank i ∧ C.step i < C.step j)).image C.birth)

def death (i : C.Job) := (C.ends i).min' (insert_nonempty _ _)

theorem mem_ends (i : C.Job) {t : ℕ} :
    t ∈ C.ends i ↔ t = C.time (C.last+1) ∨ ∃ j : C.Job,
      (C.role j = C.role i ∧ C.rank j = C.rank i ∧ C.step i < C.step j) ∧ C.birth j = t := by
  simp [ends]

theorem death_le (i : C.Job) : C.death i ≤ C.time (C.last+1) :=
  min'_le (C.ends i) _ (mem_insert_self _ _)

theorem birth_lt_death (i : C.Job) : C.birth i < C.death i := by
  have hd : C.death i ∈ C.ends i := min'_mem _ _
  rcases (C.mem_ends i).mp hd with he | ⟨j,⟨_,_,hj⟩,e⟩
  · rw [he]
    exact (C.birth_bounds i).2.trans_le (C.time_strict.monotone (Nat.succ_le_succ (C.step_le i)))
  · rw [← e]
    exact (C.birth_bounds i).2.trans_le
      ((C.time_strict.monotone hj).trans (C.birth_bounds j).1)

theorem checkpoint_succ (n : ℕ) : C.checkpoint n + 1 = C.time (n+1) := by
  have h : C.time n < C.time (n+1) := C.time_strict (Nat.lt_succ_self n)
  unfold checkpoint
  omega

def tape : Prefix C.Job where
  T := C.checkpoint C.last
  start := C.birth
  stop := C.death
  height i := C.height (C.step i) (C.role i) (C.rank i)
  red _ := false
  valid := C.birth_lt_death
  pos _ := C.pos _ _ _
  endBy i := (C.death_le i).trans_eq (C.checkpoint_succ C.last).symm

theorem start_bounds (i : C.Job) :
    C.time (C.step i) ≤ C.tape.start i ∧ C.tape.start i < C.time (C.step i+1) :=
  C.birth_bounds i

theorem active_iff (i : C.Job) (t : ℕ) : C.tape.Active i t ↔
    t < C.time (C.last+1) ∧ C.tape.start i ≤ t ∧
    ∀ j : C.Job, C.role j = C.role i → C.rank j = C.rank i →
      C.step i < C.step j → t < C.tape.start j := by
  constructor
  · rintro ⟨hs,he⟩
    refine ⟨he.trans_le (C.death_le i),hs,?_⟩
    intro j hrole hrank hstep
    exact he.trans_le (min'_le (C.ends i) (C.birth j)
      ((C.mem_ends i).mpr (.inr ⟨j,⟨hrole,hrank,hstep⟩,rfl⟩)))
  · rintro ⟨ht,hs,h⟩
    refine ⟨hs,?_⟩
    change t < C.death i
    have hd : C.death i ∈ C.ends i := min'_mem _ _
    rcases (C.mem_ends i).mp hd with he | ⟨j,⟨hrole,hrank,hstep⟩,e⟩
    · exact ht.trans_eq he.symm
    · exact (h j hrole hrank hstep).trans_eq e

end Calendar
end DSA.Hardness
