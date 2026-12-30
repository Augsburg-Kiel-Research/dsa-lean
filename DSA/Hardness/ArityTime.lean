/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Six

@[expose] public section

/-!
# One round of odd arity

The head timetable already implements the sequence of merges and
four-step divisions. The last waiting job now plays the role of the
terminal. One unit of its height is transferred to the current head.
The final merge returns this unit, so all final children have height 21.
-/

namespace DSA.Hardness.Arity
open Finset
open Spacing.Division (Kind)
open Spacing.Division.Kind

def iters (r : ℕ) := (r-3)/2
abbrev Stage (r : ℕ) := Fin (iters r+1)
abbrev Piece (r : ℕ) := Head.Timed.Id (iters r+1)
def span (r : ℕ) := 1+5*(iters r+1)

variable {r b : ℕ} {J : Type}

theorem width (hr : 7 ≤ r ∧ r%2 = 1) : 2*(iters r+1)+1 = r := by
  unfold iters
  omega

def head : Piece r := Head.Timed.root
def terminal : Piece r := Head.Timed.due (Fin.last (iters r))
def waiting (i : Fin (iters r)) : Piece r := Head.Timed.due i.castSucc
def part (j : Stage r) (k : Kind) : Piece r := Head.Timed.job j k
def current (j : Stage r) : Piece r := Head.Timed.current j
def before (j : Stage r) := 1+5*j.val
def bonus (j : Stage r) : ℕ := if j.val < iters r then 1 else 0

def size (j : Stage r) : Kind → ℕ
  | parent => 63 + bonus j
  | ten => 30
  | eleven => 33 + bonus j
  | first | last => 21
  | second => 21 + bonus j
  | three => 9
  | four => 12

def units : Piece r → ℕ
  | .inl _ => 22
  | .inr (.inl j) => 41 + bonus j
  | .inr (.inr (j,k)) => size j k

def offset : Piece r → ℕ
  | .inl _ => 0
  | .inr (.inl j) => 42*j.val+22
  | .inr (.inr (j,k)) => 42*j.val + 3*Spacing.Division.offset k

def arrival (p : Piece r) := 1+Head.Timed.start p
def leaving (p : Piece r) := 1+Head.Timed.stop p
def survives (p : Piece r) := decide (leaving p = span r + 1)

def color (c : Bool) : Piece r → Bool
  | .inr (.inr (_,last)) => !c
  | _ => c

theorem times (p : Piece r) :
    1 ≤ arrival p ∧ arrival p < leaving p ∧ leaving p ≤ span r+1 := by
  have := Head.Timed.times p
  unfold arrival leaving span
  omega

theorem sizes (p : Piece r) : 9 ≤ units p ∧ units p ≤ 64 := by
  rcases p with ⟨⟩ | j | ⟨j,k⟩
  · simp [units]
  · simp only [units,bonus]; split <;> omega
  · cases k <;> simp only [units,size,bonus] <;> (try split) <;> omega

theorem terminal_size : units (terminal (r := r)) = 41 := by
  simp [terminal, Head.Timed.due, units, bonus]

theorem waiting_size (i : Fin (iters r)) : units (waiting i) = 42 := by
  simp [waiting, Head.Timed.due, units, bonus, i.isLt]

theorem current_size (i : Stage r) : units (current i) = 22 := by
  unfold current Head.Timed.current
  split
  · simp only [Head.Timed.job, units, size, bonus]
    split <;> omega
  · rfl

abbrev Next (P : Prefix J) (r : ℕ) := J ⊕ P.Last × Piece r

def base (P : Prefix J) (r : ℕ) (c : Bool) := P.T + if c then 0 else span r

def oldStop (P : Prefix J) (r : ℕ) (j : J) :=
  if P.stop j = P.T+1 then base P r (P.red j)+1 else P.stop j

def newStop (P : Prefix J) (r : ℕ) (j : P.Last) (p : Piece r) :=
  if survives p then P.T+2*span r+1 else base P r (P.red j.val)+leaving p

theorem phase (P : Prefix J) (r : ℕ) (c : Bool) :
    P.T ≤ base P r c ∧ base P r c ≤ P.T+span r := by
  unfold base
  split <;> omega

theorem old_times (P : Prefix J) (r : ℕ) (j : J) :
    P.stop j ≤ oldStop P r j ∧ oldStop P r j ≤ P.T+span r+1 := by
  have := phase P r (P.red j)
  have := P.endBy j
  unfold oldStop
  split <;> omega

theorem new_times (P : Prefix J) (r : ℕ) (j : P.Last) (p : Piece r) :
    base P r (P.red j.val)+arrival p < newStop P r j p ∧ newStop P r j p ≤ P.T+2*span r+1 := by
  have := phase P r (P.red j.val)
  have := times p
  unfold newStop
  split <;> omega

def extend (P : Prefix J) (r : ℕ) (hb : 0 < b) : Prefix (Next P r) where
  T := P.T+2*span r
  start := Sum.elim P.start (fun v => base P r (P.red v.1.val) + arrival v.2)
  stop := Sum.elim (oldStop P r) (fun v => newStop P r v.1 v.2)
  height := Sum.elim P.height (fun v => units v.2 * b)
  red := Sum.elim P.red (fun v => color (P.red v.1.val) v.2)
  valid := by
    rintro (j | ⟨j,p⟩)
    · exact (P.valid j).trans_le (old_times P r j).1
    · exact (new_times P r j p).1
  pos := by
    rintro (j | ⟨j,p⟩)
    · exact P.pos j
    · exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 9) (sizes p).1) hb
  endBy := by
    rintro (j | ⟨j,p⟩)
    · exact (old_times P r j).2.trans (by omega)
    · exact (new_times P r j p).2

end DSA.Hardness.Arity
