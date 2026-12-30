/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.AritySwaps
public import DSA.Hardness.ArityCountWindow

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

open Spacing.Division (Kind)
open Spacing.Division.Kind

namespace Phase

variable {ι : Type} {H r a D Φ : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source)
    {lo hi : ℕ → ℕ} {T R S : Finset ℕ} {c : Bool}

/-- Only children already released are kept in the projection. -/
def doneRows (k : Kind) (n : ℕ) :=
  (univ.filter fun i : Stage r => i.val < n).biUnion fun i => P.row (part i k)

def moving (n : ℕ) :=
  if h : 0 < n ∧ n ≤ iters r+1 then P.row (part ⟨n-1,by omega⟩ second) else P.row head

theorem moving_current (i : Stage r) :
    P.moving i.val = P.row (current i) := by
  unfold moving current Head.Timed.current
  split <;> split <;> first | rfl | omega

theorem moving_next (i : Stage r) :
    P.moving (i.val+1) = P.row (part i second) := by
  unfold moving
  split
  · rfl
  · omega

theorem doneRows_mem {k : Kind} {n x : ℕ} :
    x ∈ P.doneRows k n ↔ ∃ i : Stage r, i.val < n ∧ x ∈ P.row (part i k) := by
  simp [doneRows]

theorem doneRows_empty (k : Kind) : P.doneRows k 0 = ∅ := by
  simp [doneRows]

theorem doneRows_next (k : Kind) (i : Stage r) :
    P.doneRows k (i.val+1) = P.doneRows k i.val ∪ P.row (part i k) := by
  ext x
  rw [P.doneRows_mem,mem_union,P.doneRows_mem]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases e : j = i
    · exact .inr (e ▸ h)
    · have : j.val ≠ i.val := fun e' => e (Fin.ext e')
      exact .inl ⟨j,by omega,h⟩
  · rintro (⟨j,hj,h⟩|h)
    · exact ⟨j,by omega,h⟩
    · exact ⟨i,by omega,h⟩

theorem doneRows_card (k : Kind) (n : ℕ) :
    (P.doneRows k n).card ≤ (iters r+1)*source.card := by
  apply card_biUnion_le.trans
  refine (sum_le_sum fun i _ => P.row_card (part i k)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem doneRed : P.output true =
    P.doneRows first (iters r+1) ∪ P.moving (iters r+1) := by
  have last : P.moving (iters r+1) = P.row (part (Fin.last (iters r)) second) :=
    P.moving_next (Fin.last (iters r))
  ext x
  rw [last, mem_union,P.doneRows_mem,P.mem_output]
  constructor
  · rintro ⟨p,hc,h⟩
    rcases (ends p.val).mp p.property with ⟨i,e⟩|⟨i,e⟩|e
    · rw [e] at h
      exact .inl ⟨i,i.isLt,h⟩
    · rw [e] at hc
      contradiction
    · rw [e] at h
      exact .inr h
  · rintro (⟨i,_,h⟩|h)
    · exact ⟨endPiece (.inl i),rfl,h⟩
    · exact ⟨endPiece (.inr (.inr ())),rfl,h⟩

theorem doneBlue : P.output false = P.doneRows last (iters r+1) := by
  ext x
  rw [P.doneRows_mem,P.mem_output]
  constructor
  · rintro ⟨p,hc,h⟩
    rcases (ends p.val).mp p.property with ⟨i,e⟩|⟨i,e⟩|e
    · rw [e] at hc
      contradiction
    · rw [e] at h
      exact ⟨i,i.isLt,h⟩
    · rw [e] at hc
      contradiction
  · rintro ⟨i,_,h⟩
    exact ⟨endPiece (.inr (.inl i)),rfl,h⟩

theorem output_le (c : Bool) :
    (P.output c).card ≤ (iters r+1)*source.card + if c then source.card else 0 := by
  cases c
  · rw [P.doneBlue]
    exact P.doneRows_card _ _
  · rw [P.doneRed]
    have h : (P.moving (iters r+1)).card ≤ source.card := by
      unfold moving
      split <;> apply P.row_card
    exact (card_union_le _ _).trans (Nat.add_le_add (P.doneRows_card _ _) h)

variable [Fintype ι]

def state (c : Bool) (R S : Finset ℕ) (n : ℕ) :=
  points B c (R ∪ P.doneRows first n ∪ P.moving n) (S ∪ P.doneRows last n)

theorem final_state (c : Bool) (R S : Finset ℕ) :
    P.state c R S (iters r+1) = points B c (R ∪ P.output true) (S ∪ P.output false) := by
  rw [state,P.doneRed,P.doneBlue,union_assoc]

end Phase

end DSA.Hardness.Arity
