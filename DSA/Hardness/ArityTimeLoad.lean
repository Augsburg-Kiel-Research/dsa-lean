/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeMass

@[expose] public section

/-!
# Both colors preserve total load at all times
-/

namespace DSA.Hardness.Arity
open Finset

variable {J : Type} (P : Prefix J) {a r : ℕ}

private def contribution (t : ℕ) (j : J) : ℕ := if P.Active j t then P.height j else 0

private theorem load_eq [Fintype J] (t : ℕ) :
    P.input.load t = ↑(∑ j, contribution P t j) := by
  simp only [Instance.load, Instance.live, sum_filter, Prefix.active_iff, contribution,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rfl


theorem after_start (ha : 0 < a) (j : P.Last) (p : Piece r)
    {t : ℕ} (ht : t ≤ P.T+2*span r) (after : base P r (P.red j.val) < t) :
    (extend P r ha).Active (.inr (j,p)) t ↔
      Head.Timed.Active p (min (t-(base P r (P.red j.val)+1)) (5*(iters r+1))) := by
  by_cases hind : base P r (P.red j.val)+span r ≤ t
  · rw [persistent P ha j p hind ht, survives_iff, min_eq_right]
    unfold span at hind
    omega
  · let z := t-(base P r (P.red j.val)+1)
    have hz : z ≤ 5*(iters r+1) := by unfold z; unfold span at hind; omega
    rw [min_eq_left hz]
    exact (show (extend P r ha).Active (.inr (j,p)) t ↔
      (extend P r ha).Active (.inr (j,p)) (base P r (P.red j.val)+1+z) by
        rw [show base P r (P.red j.val)+1+z = t by unfold z; omega]).trans (active P ha j p hz)

private theorem active_mass (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) (j : P.Last)
    {t : ℕ} (ht : t ≤ P.T+2*span r) (after : base P r (P.red j.val) < t) :
    (∑ k : Piece r, contribution (extend P r ha) t (.inr (j,k))) = 21*r*a := by
  let z := min (t-(base P r (P.red j.val)+1)) (5*(iters r+1))
  have h := mass hr z (min_le_right _ _)
  rw [← h,Head.Timed.atTime, sum_mul, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [contribution, after_start P ha j p ht after]
  rfl

private theorem terminal_mass (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) (hu : P.Uniform (21*r*a))
    {t : ℕ} (ht : t ≤ P.T+2*span r) (j : P.Last) :
    contribution (extend P r ha) t (.inl j.val) +
      (∑ k : Piece r, contribution (extend P r ha) t (.inr (j,k))) =
        contribution P (min t P.T) j.val := by
  have old : (extend P r ha).Active (.inl j.val) t ↔
      P.start j.val ≤ t ∧ t ≤ base P r (P.red j.val) := by
    change (P.start j.val ≤ t ∧ t < oldStop P r j.val) ↔ _
    rw [oldStop, ite_eq_left j.property]
    omega
  have alive := P.parent_alive j
  have hp := phase P r (P.red j.val)
  by_cases h : t ≤ base P r (P.red j.val)
  · have eq : (extend P r ha).Active (.inl j.val) t ↔ P.Active j.val (min t P.T) := by
      rw [old]
      unfold Prefix.Active at alive ⊢
      omega
    have inactive (k : Piece r) : ¬ (extend P r ha).Active (.inr (j,k)) t := by
      intro hk
      have : base P r (P.red j.val) + arrival k ≤ t := hk.1
      have := times k
      omega
    simp only [contribution, inactive, ite_false, sum_const_zero, add_zero, eq]
    rfl
  · have inactive : ¬ (extend P r ha).Active (.inl j.val) t := fun ht' => h (old.mp ht').2
    rw [active_mass P hr ha j ht (by omega)]
    simp only [contribution, inactive, ite_false, zero_add, min_eq_right (by omega : P.T ≤ t),
      alive, ite_true, hu j]

private theorem earlier_mass (ha : 0 < a) (t : ℕ) {j : J} (hj : P.stop j ≠ P.T+1) :
    contribution (extend P r ha) t (.inl j) = contribution P (min t P.T) j := by
  have eq : (extend P r ha).Active (.inl j) t ↔ P.Active j (min t P.T) := by
    change (P.start j ≤ t ∧ t < oldStop P r j) ↔ _
    rw [oldStop, ite_eq_right hj]
    have := P.endBy j
    unfold Prefix.Active
    omega
  simp only [contribution, eq]
  rfl

/-- Extending by two phases preserves all earlier loads and repeats the
old terminal load in each new slot. -/
theorem extend_load [Fintype J] (P : Prefix J) {a : ℕ}
    (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) (hu : P.Uniform (21*r*a))
    (t : ℕ) (ht : t ≤ P.T+2*span r) :
    (extend P r ha).input.load t = P.input.load (min t P.T : ℕ) := by
  rw [load_eq, load_eq, Nat.cast_inj, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => P.stop j = P.T+1)
      (fun j => contribution (extend P r ha) t (.inl j)),
    ← Fintype.sum_subtype_add_sum_subtype (fun j => P.stop j = P.T+1)
      (contribution P (min t P.T)),
    add_right_comm, ← sum_add_distrib]
  exact congrArg₂ (· + ·) (Fintype.sum_congr _ _ (terminal_mass P hr ha hu ht))
    (Fintype.sum_congr _ _ (fun j => earlier_mass P ha t j.property))

end DSA.Hardness.Arity
