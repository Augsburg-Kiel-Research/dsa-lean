/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PrefixCount
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The five snapshots in each phase

Each old terminal index identifies eight jobs over the two phases,
including the old parent itself. The first snapshot of the blue phase
is also the last snapshot of the red phase. Throughout the opposite
phase the local clock is fixed at zero for blue and four for red.
-/

namespace DSA.Hardness.Prefix

open Spacing.Division (Kind live size)
open Spacing.Division.Kind

variable {J : Type} (P : Prefix J) {a : ℕ}

def phaseStart (r : Bool) := P.T + if r then 0 else 4

def stage (j : P.Last) (k : Kind) : P.Next :=
  if hk : k = parent then .inl j.val else .inr (j,⟨k,hk⟩)

@[simp] theorem stage_parent (j : P.Last) : P.stage j parent = .inl j.val := rfl

@[simp] theorem stage_piece (j : P.Last) (k : Piece) :
    P.stage j k.val = .inr (j,k) := by
  unfold stage
  rw [dite_eq_right k.property]

@[simp] theorem stage_inj {i j : P.Last} {k l : Kind} :
    P.stage i k = P.stage j l ↔ i = j ∧ k = l := by
  refine ⟨?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  unfold stage
  split <;> split <;> intro e
  · exact ⟨Subtype.ext (Sum.inl.inj e), by subst_vars; rfl⟩
  · contradiction
  · contradiction
  · have eq := Prod.mk.inj (Sum.inr.inj e)
    exact ⟨eq.1, congrArg Subtype.val eq.2⟩

theorem stage_injective : Function.Injective (fun p : P.Last × Kind => P.stage p.1 p.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  exact Prod.ext (P.stage_inj.mp h).1 (P.stage_inj.mp h).2

theorem stage_height (ha : 0 < a) (hu : P.Uniform (21*a)) (j : P.Last) (k : Kind) :
    (P.extend ha).height (P.stage j k) = size k * a := by
  by_cases hk : k = parent
  · subst k
    exact hu j
  · rw [show P.stage j k = .inr (j,⟨k,hk⟩) from P.stage_piece j ⟨k,hk⟩]
    rfl

theorem stage_red (ha : 0 < a) (j : P.Last) (k : Kind) :
    (P.extend ha).red (P.stage j k) = if k = last then !P.red j.val else P.red j.val := by
  cases k <;> rfl

theorem stage_child (ha : 0 < a) (j : P.Last) (i : Fin 3) :
    P.stage j (childPiece i).val = (P.child ha j i).val :=
  P.stage_piece j (childPiece i)

theorem final_colors (ha : 0 < a) (j : P.Last) :
    (P.extend ha).red (P.stage j first) = P.red j.val ∧
    (P.extend ha).red (P.stage j last) = !P.red j.val ∧
    (P.extend ha).red (P.stage j second) = P.red j.val := ⟨rfl, rfl, rfl⟩

private theorem parent_live (z : Fin 5) : parent ∈ live z ↔ z.val = 0 := by
  fin_cases z <;> decide

private theorem piece_live (k : Piece) (z : Fin 5) :
    k.val ∈ live z ↔ arrival k ≤ z.val ∧ z.val < leaving k := by
  rcases k with ⟨k,hk⟩
  cases k <;> first | contradiction | (fin_cases z <;> decide +revert)

private theorem local_clock (r : Bool) (z : Fin 5) (j : P.Last) :
    (if P.red j.val = r then z else if r then 0 else 4 : Fin 5).val =
      min 4 (P.phaseStart r + z.val - P.base j.val) := by
  cases r <;> cases hc : P.red j.val <;> simp [phaseStart, base, hc] <;> omega

/-- At each of the ten named snapshots, membership in the division
table is equivalent to activity of the corresponding timed request. -/
theorem stage_active_iff (ha : 0 < a) (r : Bool) (z : Fin 5) (j : P.Last) (k : Kind) :
    (P.extend ha).Active (P.stage j k) (P.phaseStart r + z.val) ↔
      k ∈ live (if P.red j.val = r then z else if r then 0 else 4) := by
  have ht : P.T ≤ P.phaseStart r + z.val ∧ P.phaseStart r + z.val ≤ P.T+8 := by
    unfold phaseStart
    split <;> omega
  by_cases hk : k = parent
  · subst k
    rw [parent_live, P.local_clock]
    change (P.start j.val ≤ P.phaseStart r + z.val ∧
      P.phaseStart r + z.val < P.nextStop j.val) ↔ _
    have := (P.parent_alive j).1
    rw [nextStop, ite_eq_left j.property]
    omega
  · let p : Piece := ⟨k,hk⟩
    change (P.extend ha).Active (P.stage j p.val) _ ↔ p.val ∈ _
    rw [stage_piece, piece_live, P.local_clock]
    change (P.base j.val + arrival p ≤ P.phaseStart r + z.val ∧
      P.phaseStart r + z.val < P.pieceStop j.val p) ↔ _
    have := piece_times p
    unfold pieceStop
    split
    · rename_i h
      have : leaving p = 5 := by simpa [persistent] using h
      omega
    · rename_i h
      have : leaving p ≠ 5 := by simpa [persistent] using h
      omega

/-- All terminal requests are exactly the three surviving children
of each terminal parent. -/
theorem stage_terminal (ha : 0 < a) (j : P.Last) (k : Kind) :
    (P.extend ha).stop (P.stage j k) = (P.extend ha).T + 1 ↔ k ∈ live 4 := by
  rw [← terminal_iff]
  change (P.extend ha).Active (P.stage j k)
    (P.phaseStart false + (4 : Fin 5).val) ↔ _
  rw [P.stage_active_iff]
  cases P.red j.val <;> rfl

private theorem active_has_stage (ha : 0 < a) {t : ℕ} (ht : P.T ≤ t)
    {u : P.Next} (hu : (P.extend ha).Active u t) :
    ∃ (j : P.Last) (k : Kind), u = P.stage j k := by
  rcases u with u | ⟨j,k⟩
  · have eq : P.stop u = P.T+1 := by
      have endBy := P.endBy u
      have stop : t < P.nextStop u := hu.2
      unfold nextStop at stop
      split at stop <;> omega
    exact ⟨⟨u,eq⟩,parent,rfl⟩
  · exact ⟨j,k.val,(P.stage_piece j k).symm⟩

/-- The active jobs consist of the batches in the current phase and
the stationary batches of the opposite color. -/
theorem phase_active (ha : 0 < a) (r : Bool) (z : Fin 5) (u : P.Next) :
    (P.extend ha).Active u (P.phaseStart r + z.val) ↔
      (∃ j : P.Last, P.red j.val = r ∧ ∃ k ∈ live z, u = P.stage j k) ∨
      (∃ j : P.Last, P.red j.val ≠ r ∧
        ∃ k ∈ live (if r then 0 else 4), u = P.stage j k) := by
  constructor
  · intro hu
    have ht : P.T ≤ P.phaseStart r + z.val := by unfold phaseStart; omega
    obtain ⟨j,k,rfl⟩ := P.active_has_stage ha ht hu
    rw [P.stage_active_iff] at hu
    by_cases hc : P.red j.val = r
    · rw [ite_eq_left hc] at hu
      exact Or.inl ⟨j,hc,k,hu,rfl⟩
    · rw [ite_eq_right hc] at hu
      exact Or.inr ⟨j,hc,k,hu,rfl⟩
  · rintro (⟨j,hc,k,hk,rfl⟩ | ⟨j,hc,k,hk,rfl⟩)
    · rw [P.stage_active_iff, ite_eq_left hc]
      exact hk
    · rw [P.stage_active_iff, ite_eq_right hc]
      exact hk

end DSA.Hardness.Prefix
