/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityInitial
public import DSA.Hardness.ArityCountSuccess
public import DSA.Hardness.ArityCountValid

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

open Spacing.Division (Kind)
open Spacing.Division.Kind

namespace Phase

variable {ι : Type} {H r a D Φ : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source)
    {lo hi : ℕ → ℕ} {T R S : Finset ℕ} {c : Bool}

variable [Fintype ι] {P}

/-- Count simultaneous swaps without ever charging a whole parent
for a single failed iteration. -/
theorem phase_points (c : Bool) (hr : 7 ≤ r ∧ r%2 = 1) (ha : 0 < a)
    (h : P.Tight lo hi T) (u : R ⊆ blocked) (v : S ⊆ blocked)
    (miss : source.card*a ≤ T.card*a + Φ*a + 6*D) :
    (points B c (R ∪ source) S + (iters r+1)*source.card)*a ≤
      points B c (R ∪ P.output true) (S ∪ P.output false)*a +
      r*(6*budget Φ D a + 18*D) := by
  let C := P.census lo hi T
  have valid : C.Valid Φ D a := P.valid h miss
  have ok : P.Passes lo hi T := P.success ha h
  have few (i : Stage r) :
      source.card*a ≤ (C.good a i).card*a + 6*budget Φ D a + 18*D := by
    have hc : source.card*a ≤ (C.controlled a).card*a + 2*budget Φ D a :=
      C.controlled_bound hr.2 valid
    have hb := C.exception_bound hr.2 valid i
    have add := congrArg (· * a) (card_sdiff_add_card_eq_card (C.good_subset a i))
    rw [Nat.add_mul] at add
    unfold Census.exceptions at hb
    omega
  have through (n : ℕ) (hn : n ≤ iters r+1) :
      (points B c (R ∪ source) S + n*source.card)*a ≤ P.state c R S n*a +
        (2*n+1)*(6*budget Φ D a + 18*D) := by
    induction n with
    | zero =>
      have start := Nat.mul_le_mul_right a (initial_points c h ok u v)
      rw [Nat.add_mul,Nat.add_mul] at start
      have := few 0
      simp only [zero_mul,mul_zero,add_zero,zero_add,one_mul]
      unfold C at *
      omega
    | succ n ih =>
      let i : Stage r := ⟨n,hn⟩
      have step := Nat.mul_le_mul_right a (next_points c h ok u v i)
      rw [Nat.add_mul,Nat.add_mul, Nat.mul_right_comm _ 2] at step
      have := few i
      have prev := ih (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_mul,
        show 2*(n+1)+1 = (2*n+1)+2 by omega, Nat.add_mul (2*n+1)]
      unfold C at *
      dsimp only [i] at step this
      omega
  have t := through (iters r+1) le_rfl
  rw [P.final_state] at t
  exact t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := width hr; omega)) _)

end Phase

end DSA.Hardness.Arity
