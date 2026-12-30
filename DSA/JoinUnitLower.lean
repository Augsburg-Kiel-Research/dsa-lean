/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnitInitial

@[expose] public section

/-!
# Comparing the two integer starting states
-/
namespace DSA.Join.BatchPair
open Batch Finset Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} {A : ℕ} (R : Queues X p κ)

noncomputable def piece (i : R.family.Object) :=
  units R.family.objects p.g i * 2^(depth p - initial R (tag R i))

theorem piece_factor (i) : blocks R i = 2^initial R (tag R i)*piece R i := by
  rw [blocks,piece,mul_left_comm,← pow_add,Nat.add_sub_of_le (initial_le R _)]

theorem piece_pos (i) : 0 < piece R i := by
  have hh := blocks_pos R i
  rw [piece_factor] at hh
  exact Nat.pos_of_mul_pos_left hh

theorem unit_lower (hA : 1/p.a ≤ (A:ℚ)) (hc : Queue.Compatible X R.tag)
    (hx : X.peak = 1) :
    opt ((unit_plan R hA hc hx).atState (show initialUnits R ≤ initialUnits R from le_rfl)) ≤
      opt (integer R (initial R)) := by
  let w (i : R.family.Object) := if 0 < initial R (tag R i) then piece R i else 1
  let v (i : R.family.Object) := if 0 < initial R (tag R i) then 1 else blocks R i
  apply (unit_plan R hA hc hx).refines _ v (w := w)
  · intro i
    unfold w
    split
    · exact piece_pos R _
    · exact Nat.one_pos
  · intro i
    rw [initial_units_eq R hc]
    rcases Nat.eq_zero_or_pos (initial R (tag R i)) with hi | hi
    · simp [w,hi]
    · rw [ite_eq_left hi,Nat.sub_add_cancel (blocks_pos R i),piece_factor]
      simp [w,hi]
  · rintro ⟨i,x,hu⟩
    change (if x = 0 then blocks R i - initialUnits R (tag R i) else 1) = v i
    rw [initial_units_eq R hc]
    have he := initial_units_eq R hc i
    rcases Nat.eq_zero_or_pos (initial R (tag R i)) with hi | hi
    · have h₀ : initialUnits R (tag R i) = 0 := by simp [he,hi]
      simp [v,hi,show x = 0 by omega]
    · have hb := blocks_pos R i
      simp only [v,ite_eq_left hi]
      split <;> omega
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro i
    rw [integral_state R (show initial R ≤ initial R from le_rfl)]
    change (piece R i.1:ℚ) = _
    rcases Nat.eq_zero_or_pos (initial R (tag R i.1)) with hi | hi
    · simp [w,v,piece_factor R i.1,hi]
    · simp [w,v,hi]

end DSA.Join.BatchPair
