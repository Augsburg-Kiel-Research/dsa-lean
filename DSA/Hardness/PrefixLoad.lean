/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Prefix

@[expose] public section

/-!
# Load of an extended timed prefix

Up to the start of its own phase a terminal request keeps its old
contribution. Once it leaves, the pieces associated with its index
contribute 21 scaled units in total, including the slots in which the
other color is processed. This counts requests, independently of any
choice of address intervals.
-/

namespace DSA.Hardness.Prefix

open Finset
open Spacing.Division (size)
open Spacing.Division.Kind

variable {J : Type} (P : Prefix J) {a : ℕ}

private def contribution (t : ℕ) (j : J) : ℕ := if P.Active j t then P.height j else 0

private theorem load_eq [Fintype J] (t : ℕ) :
    P.input.load t = ↑(∑ j, P.contribution t j) := by
  simp only [Instance.load, Instance.live, sum_filter, active_iff, contribution,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rfl

/-- Elapsed time in the phase of a parent. The final children stay alive
until the end of the extension. -/
private def part (d : ℕ) (k : Piece) :=
  if arrival k ≤ d ∧ (persistent k = true ∨ d < leaving k) then size k.val else 0

private theorem table : ∀ d : Fin 9, 0 < d.val → ∑ k : Piece, part d.val k = 21 := by
  have enum : (univ : Finset Piece) =
      {⟨ten, by decide⟩, ⟨eleven, by decide⟩, ⟨first, by decide⟩, ⟨three, by decide⟩,
       ⟨second, by decide⟩, ⟨four, by decide⟩, ⟨last, by decide⟩} := by
    ext k
    rcases k with ⟨k,hk⟩
    cases k <;> first | contradiction | simp
  simp [enum]
  decide

private theorem part_active (ha : 0 < a) (j : P.Last) (k : Piece)
    {t : ℕ} (ht : t ≤ P.T+8) (after : P.base j.val < t) :
    (P.extend ha).contribution t (.inr (j,k)) = part (t-P.base j.val) k * a := by
  have eq : (P.extend ha).Active (.inr (j,k)) t ↔
      arrival k ≤ t-P.base j.val ∧ (persistent k = true ∨ t-P.base j.val < leaving k) := by
    change (P.base j.val + arrival k ≤ t ∧ t < P.pieceStop j.val k) ↔ _
    unfold pieceStop
    cases hp : persistent k <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      false_or, true_or, and_true] <;> omega
  simp only [contribution, eq, part, ite_mul, zero_mul]
  rfl

private theorem terminal_mass (ha : 0 < a) (hu : P.Uniform (21*a))
    {t : ℕ} (ht : t ≤ P.T+8) (j : P.Last) :
    (P.extend ha).contribution t (.inl j.val) +
      (∑ k : Piece, (P.extend ha).contribution t (.inr (j,k))) =
        P.contribution (min t P.T) j.val := by
  have old : (P.extend ha).Active (.inl j.val) t ↔
      P.start j.val ≤ t ∧ t ≤ P.base j.val := by
    change (P.start j.val ≤ t ∧ t < P.nextStop j.val) ↔ _
    rw [nextStop, ite_eq_left j.property]
    omega
  have alive := P.parent_alive j
  have hp := P.phase j.val
  by_cases h : t ≤ P.base j.val
  · have eq : (P.extend ha).Active (.inl j.val) t ↔ P.Active j.val (min t P.T) := by
      rw [old]
      unfold Active at alive ⊢
      omega
    have inactive (k : Piece) : ¬ (P.extend ha).Active (.inr (j,k)) t := by
      intro hk
      have : P.base j.val + arrival k ≤ t := hk.1
      have := piece_times k
      omega
    simp only [contribution, inactive, ite_false, sum_const_zero, add_zero, eq]
    rfl
  · have inactive : ¬ (P.extend ha).Active (.inl j.val) t := fun ht' => h (old.mp ht').2
    have d := table ⟨t-P.base j.val, by omega⟩ (by simp; omega)
    simp only [P.part_active ha j _ ht (by omega), ← sum_mul]
    rw [show (∑ k : Piece, part (t-P.base j.val) k) = 21 from d]
    simp only [contribution, inactive, ite_false, zero_add, min_eq_right (by omega : P.T ≤ t),
      alive, ite_true, hu j]

private theorem earlier_mass (ha : 0 < a) (t : ℕ) {j : J} (hj : P.stop j ≠ P.T+1) :
    (P.extend ha).contribution t (.inl j) = P.contribution (min t P.T) j := by
  have eq : (P.extend ha).Active (.inl j) t ↔ P.Active j (min t P.T) := by
    change (P.start j ≤ t ∧ t < P.nextStop j) ↔ _
    rw [nextStop, ite_eq_right hj]
    have := P.endBy j
    unfold Active
    omega
  simp only [contribution, eq]
  rfl

/-- Extending by two phases preserves all earlier loads and repeats the
old terminal load in each of the eight new slots. -/
theorem extend_load [Fintype J] (P : Prefix J) {a : ℕ}
    (ha : 0 < a) (hu : P.Uniform (21*a))
    (t : ℕ) (ht : t ≤ P.T+8) :
    (P.extend ha).input.load t = P.input.load (min t P.T : ℕ) := by
  rw [load_eq, load_eq, Nat.cast_inj, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => P.stop j = P.T+1)
      (fun j => (P.extend ha).contribution t (.inl j)),
    ← Fintype.sum_subtype_add_sum_subtype (fun j => P.stop j = P.T+1)
      (P.contribution (min t P.T)),
    add_right_comm, ← sum_add_distrib]
  exact congrArg₂ (· + ·) (Fintype.sum_congr _ _ (P.terminal_mass ha hu ht))
    (Fintype.sum_congr _ _ (fun j => P.earlier_mass ha t j.property))

end DSA.Hardness.Prefix
