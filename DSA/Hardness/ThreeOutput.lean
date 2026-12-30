/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.ThreeRecover
public import DSA.Hardness.ThreePaddingRepeat
public import DSA.Hardness.ThreeArray
public import DSA.Hardness.TwoSeat

@[expose] public section

/-!
# The explicit three-height reduction

All three heights occur. The square array is determined by the
number of clauses. Its side is chosen before the matching tests
are compiled, with isolated triples filling the unused positions.
-/

namespace DSA.Hardness.Triples.ThreePadding
open Finset
variable {M V b : ℕ} (F : Formula M V) (hM : 0 < M)

theorem side_pos (hM : 0 < M) : 0 < side M := lt_of_lt_of_le (by decide) (side_ge hM)

def calendar :=
  Three.tests (values (extra M) F) (witnesses (extra M) F) (bits M) (rows_pos hM)

def output :=
  Three.Array.tape (side M) (side_pos hM) (calendar F hM).tape

theorem output_peak : (output F hM).input.peak = (peak M : ℚ) := by
  apply Three.Array.peak _ _ (rows_eq M)
  have e := Two.program_peak (lists F) (bits M) (rows_pos hM) (by decide : 3 ≤ 5)
  rw [Nat.mul_comm 22 (rows M)]
  exact e.le

theorem heights : (output F hM).heights = {5,6,32} :=
  Three.Array.heights (calendar F hM).tape (side_pos hM)
    (Two.compile_bounds (Two.program (values (extra M) F) (witnesses (extra M) F) (bits M))
      (6*M+extra M) 5 (rows_pos hM) (by decide))

theorem counts :
    Fintype.card (Three.Array.Job (side M) (calendar F hM).Job) =
      (84*bits M+36)*rows M+5 ∧
    (output F hM).T+1 = 84*bits M*rows M + 4*side M + 27 := by
  have jobs : Fintype.card (calendar F hM).Job = (84*bits M+24)*rows M :=
    Two.program_jobs (values (extra M) F) (witnesses (extra M) F) (bits M) 5
      (rows_pos hM) (by decide)
  have slots : (calendar F hM).tape.T+1 = 84*bits M*rows M+25 :=
    Two.program_slots (values (extra M) F) (witnesses (extra M) F) (bits M) 5
      (rows_pos hM) (by decide)
  constructor
  · rw [Three.Array.job_card (side_pos hM),jobs,← rows_eq]
    ring
  · rw [output,Three.Array.slots,slots]
    omega

theorem read :
    ∀ D y, (output F hM).Packed y (peak M+D) →
      ∃ A : Finset (Fin (rows M)), (∀ g, Set.InjOn (values (extra M) F g) ↑A) ∧
        6*M+extra M ≤ A.card + 299*side M*D + 1976 :=
  Three.Array.recover (hu := side_pos hM) (size M) (lists F) (rows_pos hM)
    (side_ge hM) (rows_eq M) rfl

variable {F} {β H : ℝ}

theorem yes {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (output F hM).Packed y (peak M) := by
  obtain ⟨B,hi,hb⟩ := perfect ha
  obtain ⟨plan⟩ := plan_of_matching _ (size M) (lists F) B hi hb
  obtain ⟨lay⟩ := Two.program_layout plan (bits M) (rows_pos hM) (by decide : 3 ≤ 5)
  exact Three.Array.place _ (side_pos hM) (rows_eq M) lay

theorem output_gap_raw (hb : F.Bounded b) (hβ : 0 < β) (bad : ∀ a, β*M ≤ (F.violated a).card)
    (hf : (output F hM).input.Feasible H) :
    peak M + (fraction β 32 b * rows M - 1976)/(299*side M) ≤ H :=
  packing_gap_raw (side_pos hM) (output_peak F hM) (deficit hM hb hβ bad) (read F hM) hf

theorem gap_large (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) (large : 2*1976 ≤ fraction β 32 b * rows M)
    (hf : (output F hM).input.Feasible H) :
    peak M + fraction β 32 b/2392 * Real.sqrt (peak M) ≤ H :=
  packing_gap (side_pos hM) (rows_eq M) rfl (output_peak F hM)
    (deficit hM hb hβ bad) (read F hM) large hf

end DSA.Hardness.Triples.ThreePadding
