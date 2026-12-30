/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeActive

@[expose] public section

/-!
# Children and terminal requests in an odd-arity round

Every stage contributes one child of each color. The last stage
adds one further child with the parent's original color.
-/

namespace DSA.Hardness.Arity
open Finset
open Spacing.Division.Kind
open Head.Timed (job start stop birth death Active)

variable {r b : ℕ} {J : Type}

abbrev End (r : ℕ) := {p : Piece r // survives p = true}

theorem ends (p : Piece r) : survives p = true ↔
    (∃ i : Stage r, p = part i first) ∨ (∃ i : Stage r, p = part i last) ∨
      p = part (Fin.last (iters r)) second := by
  rw [survives_iff]
  rcases p with ⟨⟩ | i | ⟨i,k⟩
  · simp [part, job, Active, start, stop]
  · simp [part, job, Active, start, stop]; omega
  · cases k <;> simp [part,job,Active,start,stop,birth,death,Fin.ext_iff] <;> omega

theorem end_size (p : End r) : units p.val = 21 := by
  rcases (ends p.val).mp p.property with ⟨i,h⟩ | ⟨i,h⟩ | h
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; simp [part,job,units,size,bonus]

def endPiece : Stage r ⊕ Stage r ⊕ Unit → End r
  | .inl i => ⟨part i first,(ends _).mpr (.inl ⟨i,rfl⟩)⟩
  | .inr (.inl i) => ⟨part i last,(ends _).mpr (.inr (.inl ⟨i,rfl⟩))⟩
  | .inr (.inr _) => ⟨part (Fin.last (iters r)) second,(ends _).mpr (.inr (.inr rfl))⟩

def endIndex (p : End r) : Stage r ⊕ Stage r ⊕ Unit :=
  match p.val with
  | .inr (.inr (i,first)) => .inl i
  | .inr (.inr (i,last)) => .inr (.inl i)
  | _ => .inr (.inr ())

def endEquiv (r : ℕ) : (Stage r ⊕ Stage r ⊕ Unit) ≃ End r where
  toFun := endPiece
  invFun := endIndex
  left_inv := by rintro (i|i|⟨⟩) <;> rfl
  right_inv := by
    rintro ⟨p,hp⟩
    rcases (ends p).mp hp with ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl <;> rfl

theorem end_card (hr : 7 ≤ r ∧ r%2=1) : Fintype.card (End r) = r := by
  rw [Fintype.card_congr (endEquiv r).symm]
  simp only [Fintype.card_sum,Fintype.card_unit,Stage,Fintype.card_fin]
  have := width hr
  omega

theorem red_sum (r : ℕ) (c : Bool) :
    (∑ p : End r, if color c p.val = true then 1 else 0) =
      iters r+1 + (if c then 1 else 0 : ℕ) := by
  rw [← (endEquiv r).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases c <;> simp [endEquiv,endPiece,part,job,color,Stage]

variable (P : Prefix J)

theorem old_not_end (r : ℕ) (j : J) : oldStop P r j ≠ P.T+2*span r+1 := by
  have := (old_times P r j).2
  have hp : 0 < span r := by unfold span; omega
  omega

theorem new_end (j : P.Last) (p : Piece r) :
    newStop P r j p = P.T+2*span r+1 ↔ survives p = true := by
  have := phase P r (P.red j.val)
  have := times p
  unfold newStop
  split
  · simp_all
  · rename_i h
    have ne : leaving p ≠ span r+1 := fun e => h (decide_eq_true e)
    exact iff_of_false (by omega) h

def child (hb : 0 < b) (j : P.Last) (p : End r) : (extend P r hb).Last :=
  ⟨.inr (j,p.val),(new_end P j _).mpr p.property⟩

def lastEquiv (r : ℕ) (hb : 0 < b) : (extend P r hb).Last ≃ P.Last × End r where
  toFun
    | ⟨.inl j,h⟩ => (old_not_end P r j h).elim
    | ⟨.inr (j,p),h⟩ => (j,⟨p,(new_end P j p).mp h⟩)
  invFun v := child P hb v.1 v.2
  left_inv := by
    rintro ⟨j|⟨j,p⟩,h⟩
    · exact (old_not_end P r j h).elim
    · rfl
  right_inv := by rintro ⟨j,p⟩; rfl

theorem next_uniform (r : ℕ) (hb : 0 < b) : (extend P r hb).Uniform (21*b) := by
  intro j
  obtain ⟨⟨i,p⟩,rfl⟩ := (lastEquiv P r hb).symm.surjective j
  exact congrArg (· * b) (end_size p)

variable [Fintype J]

theorem next_card (r : ℕ) :
    Fintype.card (Next P r) = Fintype.card J + Fintype.card P.Last * (1+9*(iters r+1)) := by
  rw [Fintype.card_sum,Fintype.card_prod,Head.Timed.count]

theorem last_card (hr : 7 ≤ r ∧ r%2=1) (hb : 0 < b) :
    Fintype.card (extend P r hb).Last = Fintype.card P.Last * r := by
  rw [Fintype.card_congr (lastEquiv P r hb),Fintype.card_prod,end_card hr]

theorem reds_next (r : ℕ) (hb : 0 < b) :
    (Grid.reds (extend P r hb)).card =
      Fintype.card P.Last * (iters r+1) + (Grid.reds P).card := by
  unfold Grid.reds
  rw [card_eq_sum_ones,card_eq_sum_ones,sum_filter,sum_filter,← (lastEquiv P r hb).symm.sum_comp,
    Fintype.sum_prod_type]
  have he : Fintype.card P.Last * (iters r+1) = ∑ _ : P.Last, (iters r+1) := by
    rw [sum_const,card_univ,smul_eq_mul]
  rw [he, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => red_sum r (P.red j.val)

end DSA.Hardness.Arity
