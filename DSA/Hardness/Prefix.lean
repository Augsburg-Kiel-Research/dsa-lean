/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadPrefix

@[expose] public section

/-!
# Extending a prefix by the red and blue phases

A terminal request is one whose departure was just past slot T.
The extension delays the departures of the blue terminal requests by
four slots. Each terminal index supplies seven fresh requests, even
though a packing need not put them inside that particular parent.
-/

namespace DSA.Hardness

open Finset Spacing
open Spacing.Division (Kind live size offset)
open Spacing.Division.Kind

structure Prefix (J : Type) where
  T : ℕ
  start : J → ℕ
  stop : J → ℕ
  height : J → ℕ
  red : J → Bool
  valid : ∀ j, start j < stop j
  pos : ∀ j, 0 < height j
  endBy : ∀ j, stop j ≤ T+1

namespace Prefix
variable {J : Type} (P : Prefix J) {a : ℕ}

def input : Instance J where
  start j := P.start j
  stop j := P.stop j
  height j := P.height j
  valid j := by exact_mod_cast P.valid j
  pos j := by exact_mod_cast P.pos j

theorem integral : P.input.Integral P.height := fun _ => rfl

def Active (j : J) (t : ℕ) := P.start j ≤ t ∧ t < P.stop j

instance (j : J) (t : ℕ) : Decidable (P.Active j t) := by unfold Active; infer_instance

@[simp] theorem active_iff (j : J) (t : ℕ) : P.input.Active j t ↔ P.Active j t := by
  simp [input, Instance.Active, Active]

theorem terminal_iff (j : J) : P.Active j P.T ↔ P.stop j = P.T + 1 := by
  have := P.endBy j
  have := P.valid j
  unfold Active
  omega

abbrev Last := {j : J // P.stop j = P.T+1}
abbrev Piece := {k : Kind // k ≠ parent}
abbrev Next := J ⊕ P.Last × Piece

def base (j : J) := P.T + if P.red j then 0 else 4

def arrival (k : Piece) := Head.Timed.birth k.val - 1

def leaving (k : Piece) : ℕ :=
  match k.val with
  | ten => 2
  | eleven => 3
  | three | four => 4
  | _ => 5

def persistent (k : Piece) : Bool := decide (leaving k = 5)

def nextStop (j : J) :=
  if P.stop j = P.T+1 then P.base j + 1 else P.stop j

def pieceStop (j : J) (k : Piece) :=
  if persistent k then P.T+9 else P.base j + leaving k

def nextRed (j : J) (k : Piece) : Bool :=
  if k.val = last then !P.red j else P.red j

theorem phase (j : J) : P.T ≤ P.base j ∧ P.base j ≤ P.T+4 := by
  unfold base
  split <;> omega

theorem piece_times (k : Piece) :
    1 ≤ arrival k ∧ arrival k < leaving k ∧ leaving k ≤ 5 := by
  rcases k with ⟨k,hk⟩
  cases k <;> first | contradiction | simp [arrival,leaving,Head.Timed.birth]

theorem old_times (j : J) : P.stop j ≤ P.nextStop j ∧ P.nextStop j ≤ P.T+5 := by
  have := P.phase j
  have := P.endBy j
  unfold nextStop
  split <;> omega

theorem new_times (j : J) (k : Piece) :
    P.base j + arrival k < P.pieceStop j k ∧ P.pieceStop j k ≤ P.T+9 := by
  have := P.phase j
  have := piece_times k
  unfold pieceStop
  split <;> omega

def extend (ha : 0 < a) : Prefix P.Next where
  T := P.T+8
  start := Sum.elim P.start (fun jk => P.base jk.1.val + arrival jk.2)
  stop := Sum.elim P.nextStop (fun jk => P.pieceStop jk.1.val jk.2)
  height := Sum.elim P.height (fun jk => size jk.2.val * a)
  red := Sum.elim P.red (fun jk => P.nextRed jk.1.val jk.2)
  valid := by
    rintro (j | ⟨j,k⟩)
    · exact (P.valid j).trans_le (P.old_times j).1
    · exact (P.new_times j.val k).1
  pos := by
    rintro (j | ⟨j,k⟩)
    · exact P.pos j
    · exact Nat.mul_pos (show 0 < size k.val by cases k.val <;> decide) ha
  endBy := by
    rintro (j | ⟨j,k⟩)
    · exact (P.old_times j).2.trans (by omega)
    · exact (P.new_times j.val k).2

def Uniform (w : ℕ) : Prop := ∀ j : P.Last, P.height j.val = w

theorem parent_alive (j : P.Last) : P.Active j.val P.T := (P.terminal_iff _).mpr j.property

theorem old_active (ha : 0 < a) {t : ℕ} (ht : t ≤ P.T) (j : J) :
    (P.extend ha).Active (.inl j) t ↔ P.Active j t := by
  change (P.start j ≤ t ∧ t < P.nextStop j) ↔ P.start j ≤ t ∧ t < P.stop j
  have := P.phase j
  unfold nextStop
  split <;> omega

theorem new_inactive (ha : 0 < a) {t : ℕ} (ht : t ≤ P.T) (j : P.Last) (k : Piece) :
    ¬ (P.extend ha).Active (.inr (j,k)) t := by
  intro h
  have h₁ : P.base j.val + arrival k ≤ t := h.1
  have := piece_times k
  have := P.phase j.val
  omega

def head (h : ℕ) (ha : 0 < a) : Prefix (Head.Timed.Id h) where
  T := 5*h
  start := Head.Timed.start
  stop := Head.Timed.stop
  height := Head.Timed.height a
  red j := decide (Head.Timed.tag j ≠ .blue)
  valid j := (Head.Timed.times j).1
  pos j := Nat.mul_pos (Head.Timed.sizes j).1 ha
  endBy j := (Head.Timed.times j).2

theorem head_eq (h : ℕ) (ha : 0 < a) : (head h ha).input = Head.Timed.input h ha := rfl

end Prefix
end DSA.Hardness
