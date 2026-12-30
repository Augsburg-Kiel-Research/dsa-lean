/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Prefix
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
## Terminal requests of the prefix

Each old terminal index supplies seven fresh requests. Exactly three
survive. Their address order in the intended division is first, last,
second, with the color reversed only at the middle position.
-/

namespace DSA.Hardness.Prefix
open Finset
open Spacing.Division (Kind size offset)
open Spacing.Division.Kind

variable {J : Type} (P : Prefix J) {a : ℕ}

theorem next_card [Fintype J] :
    Fintype.card P.Next = Fintype.card J + 7 * Fintype.card P.Last := by
  have hp : Fintype.card Piece = 7 := by
    unfold Piece
    rw [Fintype.card_subtype]
    have he : univ.filter (fun k : Kind => k ≠ parent) = univ.erase parent := by
      ext k
      simp
    rw [he, card_erase_of_mem (mem_univ _), card_univ]
    have hk : Fintype.card Kind = 8 := by
      have := Head.Timed.count 1
      simp only [Head.Timed.Id, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
        Fintype.card_fin] at this
      omega
    rw [hk]
  unfold Next
  rw [Fintype.card_sum, Fintype.card_prod, hp, Nat.mul_comm]

/-- Piece at each of the three positions in increasing address order. -/
def childPiece : Fin 3 → Piece
  | 0 => ⟨first, by decide⟩
  | 1 => ⟨last, by decide⟩
  | 2 => ⟨second, by decide⟩

def childIndex (k : Piece) : Fin 3 :=
  if k.val = first then 0 else if k.val = last then 1 else 2

theorem child_offset (i : Fin 3) : offset (childPiece i).val = 7*i.val := by
  fin_cases i <;> rfl

theorem child_size (i : Fin 3) : size (childPiece i).val = 7 := by
  fin_cases i <;> rfl

theorem child_persistent (i : Fin 3) : persistent (childPiece i) = true := by
  fin_cases i <;> rfl

private theorem place_child (i : Fin 3) : childIndex (childPiece i) = i := by
  fin_cases i <;> rfl

private theorem child_place (k : Piece) (hk : persistent k = true) :
    childPiece (childIndex k) = k := by
  rcases k with ⟨k,hk'⟩
  cases k <;> first | contradiction | rfl

theorem piece_terminal (j : J) (k : Piece) :
    P.pieceStop j k = P.T+8+1 ↔ persistent k = true := by
  have := P.phase j
  have := piece_times k
  unfold pieceStop
  by_cases hp : persistent k = true
  · rw [ite_eq_left hp]
    exact iff_of_true rfl hp
  · rw [ite_eq_right hp]
    have hn : leaving k ≠ 5 := by simpa [persistent] using hp
    exact iff_of_false (by omega) hp

theorem not_old (j : J) : P.nextStop j ≠ P.T+8+1 := by
  have := P.old_times j
  omega

/-- Name a terminal job by its parent and its position in that parent. -/
def child (ha : 0 < a) (j : P.Last) (i : Fin 3) : (P.extend ha).Last :=
  ⟨.inr (j, childPiece i), (P.piece_terminal j.val _).mpr (child_persistent i)⟩

def indexLast (ha : 0 < a) : (P.extend ha).Last → P.Last × Fin 3
  | ⟨.inl j, hj⟩ => False.elim (P.not_old j hj)
  | ⟨.inr (j,k), _⟩ => (j, childIndex k)

/-- All and only the three named children of each parent survive. -/
def lastEquiv (ha : 0 < a) : (P.extend ha).Last ≃ P.Last × Fin 3 where
  toFun := P.indexLast ha
  invFun x := P.child ha x.1 x.2
  left_inv := by
    rintro ⟨j | ⟨j,k⟩, hj⟩
    · exact (P.not_old j hj).elim
    · apply Subtype.ext
      change Sum.inr (α := J) (j,childPiece (childIndex k)) = Sum.inr (j,k)
      rw [child_place k ((P.piece_terminal j.val k).mp hj)]
  right_inv := by
    rintro ⟨j,i⟩
    change (j,childIndex (childPiece i)) = (j,i)
    rw [place_child]

theorem lastEquiv_child (ha : 0 < a) (j : P.Last) (i : Fin 3) :
    P.lastEquiv ha (P.child ha j i) = (j,i) :=
  (P.lastEquiv ha).apply_symm_apply (j,i)

theorem child_red (ha : 0 < a) (j : P.Last) (i : Fin 3) :
    (P.extend ha).red (P.child ha j i).val =
      if i = 1 then !P.red j.val else P.red j.val := by
  fin_cases i <;> rfl

theorem child_home (ha : 0 < a) (home : J → ℕ) (j : P.Last) (i : Fin 3) :
    Sum.elim home (fun jk : P.Last × Piece => home jk.1.val + offset jk.2.val * a)
      (P.child ha j i).val = home j.val + (7*a)*i.val := by
  change home j.val + offset (childPiece i).val * a = _
  rw [child_offset, Nat.mul_right_comm 7 i.val a]

theorem last_card [Fintype J] (ha : 0 < a) :
    Fintype.card (P.extend ha).Last = 3 * Fintype.card P.Last := by
  rw [Fintype.card_congr (P.lastEquiv ha), Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

theorem next_uniform (ha : 0 < a) : (P.extend ha).Uniform (7*a) := by
  intro k
  obtain ⟨⟨j,i⟩, rfl⟩ := (P.lastEquiv ha).symm.surjective k
  change size (childPiece i).val * a = 7*a
  rw [child_size]

open Head.Timed

theorem head_uniform (h : ℕ) (ha : 0 < a) : (head h ha).Uniform (7*a) := by
  intro j
  have hj : j.val ∈ atTime h (5*h) := mem_atTime.mpr ((head h ha).parent_alive j)
  change units j.val * a = 7*a
  rw [end_size j.val hj]

theorem head_card (h : ℕ) (ha : 0 < a) : Fintype.card (head h ha).Last = 2*h+1 := by
  have hc : Fintype.card (head h ha).Last = (atTime h (5*h)).card := by
    unfold Last
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_atTime, ← terminal_iff]
    rfl
  have hl := full h ha (5*h) le_rfl
  rw [Instance.load, live_eq] at hl
  have he : ∑ j ∈ atTime h (5*h), (Head.Timed.input h ha).height j =
      (((atTime h (5*h)).card * (7*a) : ℕ) : ℚ) := by
    rw [← sum_const_nat (s := atTime h (5*h)) (f := Head.Timed.height a) (m := 7*a)
      (fun j hj => by rw [Head.Timed.height, end_size j hj]), Nat.cast_sum]
    rfl
  rw [he, peak, Nat.cast_inj] at hl
  exact hc.trans (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 7*a) hl)

end DSA.Hardness.Prefix
