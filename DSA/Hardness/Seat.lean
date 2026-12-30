/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.CalendarLoads
public import DSA.Hardness.Embed

@[expose] public section

/-!
## A fixed placement from checkpoint assignments

At a checkpoint each role sends its ranks bijectively to rooms. A
continuing job keeps both its room and its offset. If a replacement
changes the permutation, the two ranks assigned to a given room on the
two sides of the change must have the same replacement time.
-/

namespace DSA.Hardness.Calendar
open Spacing

variable {m w : ℕ}

structure Seating (C : Calendar m) (w : ℕ) where
  home : ℕ → Fin 4 → Equiv.Perm (Fin m)
  offset : ℕ → Fin 4 → Fin m → ℕ
  stay : ∀ n, n+1 ≤ C.last → ∀ a, C.replace (n+1) a = false →
    home (n+1) a = home n a ∧ offset (n+1) a = offset n a
  synchronous : ∀ n, n+1 ≤ C.last → ∀ a x y, home n a x = home (n+1) a y →
    C.delay (n+1) a x = C.delay (n+1) a y
  single : ∀ n, n+1 ≤ C.last → C.span (n+1) = 1 ∨ ∃! a, C.replace (n+1) a = true
  inside : ∀ n, n ≤ C.last → ∀ a x,
    offset n a x + C.tape.height (C.current n a x) ≤ w
  apart : ∀ n, n ≤ C.last → ∀ a b, a ≠ b → ∀ x y, home n a x = home n b y →
    Separate (offset n a x) (C.tape.height (C.current n a x))
      (offset n b y) (C.tape.height (C.current n b y))

namespace Seating
variable {C : Calendar m} (s : C.Seating w)

/-- Read the room and offset only once, at the issuing step. -/
def room (i : C.Job) := s.home (C.step i) (C.role i) (C.rank i)

def position (i : C.Job) := s.offset (C.step i) (C.role i) (C.rank i)

/-- The checkpoint assignments agree with the fixed addresses. -/
theorem current_place (n : ℕ) (hn : n ≤ C.last) (a : Fin 4) (x : Fin m) :
    s.room (C.current n a x) = s.home n a x ∧
    s.position (C.current n a x) = s.offset n a x := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases he : C.replace (n+1) a with
    | false =>
      obtain ⟨hr,ho⟩ := s.stay n hn a he
      rw [hr, ho, C.current_stay n a x he]
      exact ih (by omega)
    | true =>
      unfold room position
      rw [C.current_eq _ hn _ _ he, C.role_current, C.rank_current]
      exact ⟨rfl,rfl⟩

theorem job_inside (i : C.Job) : s.position i + C.tape.height i ≤ w := by
  have he : C.current (C.step i) (C.role i) (C.rank i) = i := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext (C.current_eq _ (C.step_le i) _ _ i.property))
      (Prod.ext (C.role_current _ _ _) (C.rank_current _ _ _))
  have hi := s.inside _ (C.step_le i) (C.role i) (C.rank i)
  rw [he] at hi
  exact hi

private theorem checkpoint_pair (n : ℕ) (hn : n ≤ C.last) (a b : Fin 4) (x y : Fin m)
    (hne : C.current n a x ≠ C.current n b y)
    (hr : s.room (C.current n a x) = s.room (C.current n b y)) :
    Separate (s.position (C.current n a x)) (C.tape.height (C.current n a x))
      (s.position (C.current n b y)) (C.tape.height (C.current n b y)) := by
  obtain ⟨ha,hx⟩ := s.current_place n hn a x
  obtain ⟨hb,hy⟩ := s.current_place n hn b y
  rw [ha,hb] at hr
  rw [hx,hy]
  refine s.apart n hn a b ?_ x y hr
  rintro rfl
  exact hne (congrArg (C.current n a) ((s.home n a).injective hr))

/-- If an old job and a newly arrived job share a room, the old job is
unchanged throughout the step. In a one-slot step every replaced job
has already left. In a longer step there is only one changing role,
and its two ranks in this room switch at the same instant. -/
private theorem mixed (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (a b : Fin 4) (x y : Fin m)
    (hold : ¬ (C.replace (n+1) a = true ∧ C.delay (n+1) a x ≤ d))
    (hnew : C.replace (n+1) b = true ∧ C.delay (n+1) b y ≤ d)
    (hr : s.room (C.current n a x) = s.room (C.current (n+1) b y)) :
    C.current n a x = C.current (n+1) a x := by
  refine (C.current_stay n a x ?_).symm
  rw [← Bool.not_eq_true]
  intro ha
  apply hold
  refine ⟨ha, ?_⟩
  rcases s.single n hn with hi | ⟨k,_,hu⟩
  · have := C.early (n+1) a x
    omega
  · have he := (hu a ha).trans (hu b hnew.1).symm
    subst b
    rw [(s.current_place n (by omega) a x).1, (s.current_place (n+1) hn a y).1] at hr
    exact (s.synchronous n hn a x y hr).trans_le hnew.2

private theorem during_pair (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ)
    (a b : Fin 4) (x y : Fin m)
    (hne : C.during n d a x ≠ C.during n d b y)
    (hr : s.room (C.during n d a x) = s.room (C.during n d b y)) :
    Separate (s.position (C.during n d a x)) (C.tape.height (C.during n d a x))
      (s.position (C.during n d b y)) (C.tape.height (C.during n d b y)) := by
  unfold during at hne hr ⊢
  by_cases ha : C.replace (n+1) a = true ∧ C.delay (n+1) a x ≤ d
  · rw [ite_eq_left ha] at hne hr ⊢
    by_cases hb : C.replace (n+1) b = true ∧ C.delay (n+1) b y ≤ d
    · rw [ite_eq_left hb] at hne hr ⊢
      exact s.checkpoint_pair _ hn _ _ _ _ hne hr
    · rw [ite_eq_right hb] at hne hr ⊢
      have he := s.mixed n hn d b a y x hb ha hr.symm
      rw [he] at hne hr ⊢
      exact s.checkpoint_pair _ hn _ _ _ _ hne hr
  · rw [ite_eq_right ha] at hne hr ⊢
    by_cases hb : C.replace (n+1) b = true ∧ C.delay (n+1) b y ≤ d
    · rw [ite_eq_left hb] at hne hr ⊢
      have he := s.mixed n hn d a b x y ha hb hr
      rw [he] at hne hr ⊢
      exact s.checkpoint_pair _ hn _ _ _ _ hne hr
    · rw [ite_eq_right hb] at hne hr ⊢
      exact s.checkpoint_pair n (by omega) _ _ _ _ hne hr

/-- Two jobs coexisting in a room at any slot have disjoint intervals. -/
theorem active_pair {t : ℕ} {i j : C.Job} (hi : C.tape.Active i t)
    (hj : C.tape.Active j t) (hne : i ≠ j) (hr : s.room i = s.room j) :
    Separate (s.position i) (C.tape.height i) (s.position j) (C.tape.height j) := by
  have ht := C.tape.endBy i
  have := hi.2
  rcases C.locate t (by omega) with rfl | ⟨n,hn,d,hd,rfl⟩
  · rw [C.current_unique 0 (Nat.zero_le _) i hi, C.current_unique 0 (Nat.zero_le _) j hj]
      at hne hr ⊢
    exact s.checkpoint_pair 0 (Nat.zero_le _) _ _ _ _ hne hr
  · rw [(C.during_iff n hn d hd i).mp hi, (C.during_iff n hn d hd j).mp hj]
      at hne hr ⊢
    exact s.during_pair n hn d _ _ _ _ hne hr

/-- Checkpoint assignments therefore induce a genuine fixed layout for
the compiled requests, including all intermediate slots. -/
def layout : C.tape.Layout m w where
  room := s.room
  offset := s.position
  inside := s.job_inside
  apart := by
    intro i j hne hm hr
    simp only [Prefix.input, Instance.Meet, Nat.cast_lt] at hm
    have := C.tape.valid i
    have := C.tape.valid j
    apply s.active_pair (t := max (C.tape.start i) (C.tape.start j)) _ _ hne hr
    · unfold Prefix.Active
      omega
    · unfold Prefix.Active
      omega

end Seating
end DSA.Hardness.Calendar
