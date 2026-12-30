/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.StartTable
public import DSA.Hardness.CensusTime

@[expose] public section

/-!
## Initialization on a timed calendar

The first four checkpoints require full rooms. Every later checkpoint
requires a count of four, even when some space is vacant. One request
of each role at the fourth checkpoint is enough to propagate that
property across all subsequent single-role replacements.
-/

namespace DSA.Hardness.Calendar
open Finset

variable {m U : ℕ}

structure Prepared (C : Calendar m) (U : ℕ) : Prop where
  big : 6 ≤ U
  long : 7 ≤ C.last
  low : ∀ i, U-1 ≤ C.tape.height i
  init : ∀ n, n < 8 → C.replace n = StartTable.replace n
  beginning : ∀ n, n < 8 → ∀ a x, C.height n a x = StartTable.height U n a
  single : ∀ n, 4 ≤ n → n ≤ C.last → ∃! a, C.replace n a = true

namespace Prepared

variable {C : Calendar m} (p : C.Prepared U)

include p in
/-- Current heights agree with the table even for a request created
at a previous checkpoint. -/
theorem initial_height {n : ℕ} (hn : n < 8) (a : Fin 4) (x : Fin m) :
    C.tape.height (C.current n a x) = StartTable.height U n a := by
  induction n with
  | zero => exact p.beginning 0 hn a x
  | succ n ih =>
    cases he : C.replace (n+1) a with
    | false =>
      rw [C.current_stay n a x he, ih (by omega)]
      rw [p.init _ hn] at he
      exact (StartTable.unchanged U n a he).1.symm
    | true =>
      have := p.long
      change C.height (C.step (C.current (n+1) a x)) (C.role _) (C.rank _) = _
      rw [C.current_eq _ (by omega) _ _ he, C.role_current, C.rank_current]
      exact p.beginning _ hn _ _

include p in
theorem initial_load {n : ℕ} (hn : n < 4) :
    (∑ i ∈ C.tape.input.live (C.checkpoint n), C.tape.height i) = m * (4*U) := by
  have := p.long
  rw [C.live_sum n (by omega)]
  calc
    _ = ∑ a, m * StartTable.height U n a := by
      apply Fintype.sum_congr
      intro a
      rw [sum_const_nat (m := StartTable.height U n a)
        (fun x _ => p.initial_height (by omega) a x), card_univ, Fintype.card_fin]
    _ = _ := by rw [← mul_sum, StartTable.full p.big hn]

/-- Every step of the calendar is checked once, in chronological order. -/
def checks : C.tape.Checks m U (C.last-3) where
  first t := C.checkpoint t.val
  later t := C.checkpoint (t.val+4)
  lower := p.low
  full t := p.initial_load t.isLt
  count t := C.live_card _ (by omega)

variable {Room : Type} {f : Room → Finset C.Job}

theorem initial_roles (h : p.checks.Regular f) (r : Room) :
    ∀ a, C.count (f r) 3 a = 1 := by
  refine StartTable.roles p.big (C.count (f r)) ?_ ?_
  · intro n hn
    have := p.long
    rw [← C.present_height (f r) n (by omega) _ (p.initial_height (by omega))]
    exact h.full r ⟨n,hn⟩
  · intro n hn a ha
    apply C.count_stay
    rw [p.init _ (by omega)]
    exact ha

theorem later_count (h : p.checks.Regular f) (r : Room) {n : ℕ}
    (hn : 4 ≤ n) (hl : n ≤ C.last) : (∑ a, C.count (f r) n a) = 4 := by
  rw [← C.present_card (f r) n hl]
  have hc := h.count r ⟨n-4,by omega⟩
  change (C.tape.present (f r) (C.checkpoint (n-4+4))).card = 4 at hc
  rwa [Nat.sub_add_cancel hn] at hc

/-- Only one role can change at an ordinary or class checkpoint. The
other three requests remain in the room and account for three places. -/
theorem count_one (h : p.checks.Regular f) (r : Room) {n : ℕ}
    (hn : 3 ≤ n) (hl : n ≤ C.last) (a : Fin 4) : C.count (f r) n a = 1 := by
  revert a
  induction n, hn using Nat.le_induction with
  | base => exact p.initial_roles h r
  | succ n hn ih =>
    obtain ⟨b, _, unique⟩ := p.single (n+1) (by omega) hl
    have steady (a : Fin 4) (hne : a ≠ b) : C.count (f r) (n+1) a = 1 := by
      have ha : C.replace (n+1) a = false := by
        rw [← Bool.not_eq_true]
        exact fun ha => hne (unique a ha)
      rw [C.count_stay _ _ _ ha]
      exact ih (by omega) a
    have total := p.later_count h r (by omega) hl
    have others : (∑ a ∈ univ.erase b, C.count (f r) (n+1) a) = 3 := by
      rw [sum_const_nat (m := 1) (fun a ha => steady a (mem_erase.mp ha).1),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← sum_erase_add _ _ (mem_univ b), others] at total
    intro a
    by_cases he : a = b
    · rw [he]
      omega
    · exact steady a he

/-- Ranks are unique at every checkpoint from row 3 onward. -/
theorem unique_rank (h : p.checks.Regular f) (r : Room) {n : ℕ}
    (hn : 3 ≤ n) (hl : n ≤ C.last) (a : Fin 4) :
    ∃! x, C.current n a x ∈ f r := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (p.count_one h r hn hl a)
  refine ⟨x, ?_, ?_⟩
  · change C.current n a x ∈ f r
    rw [← C.mem_ranks, hx]
    exact mem_singleton_self x
  · intro y hy
    rwa [← C.mem_ranks, hx, mem_singleton] at hy

end Prepared
end DSA.Hardness.Calendar
