/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityRoundLoss
public import DSA.Hardness.ArityTimeRecovery
public import DSA.Hardness.Threshold

@[expose] public section

/-!
# Formula gap and decision test for the fixed-round grids

The copy factor and the multiplier of the side length depend only
on the source constants and the fixed number of rounds.
-/

namespace DSA.Hardness.Triples.ArityPadding

variable {M V b C : ℕ} {β H : ℝ} {Y : Prop} {F : Formula M V}

theorem recovers (t : ℕ) (F : Formula M V) :
  (scale t M).Recovery (values (extra t M) F) (witnesses (extra t M) F) :=
  (scale t M).recovery _ _ (fun {_} _ {_ _} _ _ ha => Arity.round_loss (scale t M).hr ha)

theorem peak_pos (t M : ℕ) : 0 < peak t M := by
  have := (scale t M).bits_pos
  have := (scale t M).pos
  unfold peak
  positivity

theorem peak_bounds (t : ℕ) (hM : 0 < M) :
    35280*M*bits t M ≤ peak t M ∧ peak t M ≤ 3360*factor t*M*bits t M := by
  obtain ⟨hl,hu⟩ := (scale t M).peak_bounds
  obtain ⟨lo,hi⟩ := row_bounds t hM
  refine ⟨le_trans (Nat.mul_le_mul_right _ (by omega)) hl, hu.trans ?_⟩
  rw [Nat.mul_assoc 3360 (factor t) M]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)

theorem no (t : ℕ)
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (large : 300*240^t ≤ fraction β (factor t) b * (side t M : ℝ)^2)
    (hf : (output t F).input.Feasible H) :
    (1+(fraction β (factor t) b/Arity.denominator t)/side t M)*peak t M ≤ H :=
  (scale t M).gap (recovers t F) (size t M) (lists t F) (fraction_pos hβ (factor_pos t) b).le
    large (deficit t hM hb hβ bad) hf

theorem result (t : ℕ) (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β) :
    let n := repeats t β b
    let P := output t (F.replicate n)
    let K := peak t (n*M)
    P.heights.card ≤ 11*t+6 ∧ P.input.peak = K ∧ K ≤ 3360*factor t*(n*M)*bits t (n*M) ∧
    ((∃ a, F.Satisfies a) → ∃ y, P.Packed y K) ∧
    ((∀ a, β*M ≤ (F.violated a).card) → ∀ H, P.input.Feasible H →
      (1+(fraction β (factor t) b/Arity.denominator t)/side t (n*M))*K ≤ H) := by
  intro n P K
  have pos := Nat.mul_pos (repeats_pos t β b) hM
  exact ⟨distinct t (F.replicate n),output_peak t (F.replicate n),(peak_bounds t pos).2,
    fun ⟨a,ha⟩ => yes t (F := F.replicate n) (Formula.replicate_yes ha n),
    fun bad _ hf => no t pos (Formula.replicate_bounded hb n) hβ
      (Formula.replicate_bad bad n) (repeats_large t hM hβ b) hf⟩

theorem separation (t M : ℕ) {γ : ℝ} (hc : 0 < C)
    (large : (Arity.denominator t : ℝ) < C*γ) :
    (1+1/((C*side t M : ℕ) : ℝ))*peak t M <
      (1+(γ/Arity.denominator t)/side t M)*peak t M := by
  apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr (peak_pos t M))
  apply add_lt_add_right
  have hr := (scale t M).pos
  have hd := Arity.denominator_pos t
  rw [Nat.cast_mul]
  field_simp
  simpa [mul_comm] using large

theorem accuracy (t : ℕ) (hM : 0 < M) (C : ℕ) :
    (C*side t M)^(t+2) ≤ C^(t+2)*factor t*M := by
  rw [mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((side_power t M).1.trans (row_bounds t hM).2)

theorem decision (t : ℕ) (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : (Arity.denominator t : ℝ) < C*fraction β (factor t) b) :
    let n := repeats t β b
    let P := output t (F.replicate n)
    let d := C*side t (n*M)
    0 < d ∧ d^(t+2) ≤ C^(t+2)*factor t*(n*M) ∧ Decodes P (peak t (n*M)) d Y := by
  intro n P d
  have pos := Nat.mul_pos (repeats_pos t β b) hM
  have hd := Nat.mul_pos hc (scale t (n*M)).pos
  obtain ⟨_,_,_,yes',no'⟩ := result t hM hb hβ
  exact ⟨hd,accuracy t pos C,decodes P hd (separation t (n*M) hc large)
    (fun h => yes' (hy h)) (fun h => no' (hn h))⟩

end DSA.Hardness.Triples.ArityPadding
