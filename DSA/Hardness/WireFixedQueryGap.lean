/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireRestricted
public import DSA.Hardness.WireFixedSchedule
public import DSA.Hardness.FixedDecision

@[expose] public section

namespace DSA.Hardness.Wire.Fixed
open Triples ThreePadding

private theorem threeFromJobs {M V b C : ℕ} {β : ℝ} {F : Formula M V}
    {Y : Prop} {A : Set Query} {s : List Job}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 299*64 < C*fraction β 32 b)
    (sep : SeparatesOn (fun H => H = {5,6,32}) A)
    (p : Prints (job (ThreePadding.output (F.replicate (repeats β b))
      (Nat.mul_pos (repeats_pos hβ b) hM))) s) :
    Y ↔ (C*side (repeats β b*M),ThreePadding.peak (repeats β b*M),s) ∈ A := by
  have pos := Nat.mul_pos (repeats_pos hβ b) hM
  have hu := side_pos pos
  have r := three_heights hM hb hβ
  exact p.separates (D := fun H => H = {5,6,32}) (Y := Y)
    (Nat.mul_pos hc hu) r.2.1 r.1 sep (fun y => r.2.2.2.1 (hy y))
    (fun k => r.2.2.2.2 (hn k)) (ThreePadding.separation hu (peak_eq _) hc large)

private theorem sixFromJobs {M V b C : ℕ} {β : ℝ} {F : Formula M V}
    {Y : Prop} {A : Set Query} {s : List Job}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 540*48 < C*fraction β 32 b)
    (sep : SeparatesOn (fun H => H = {5,6,7,12,24,48}) A)
    (p : Prints (job (sixOutput (F.replicate (sixRepeat β b))
      (Nat.mul_pos (sixRepeat_pos β b) hM))) s) :
    Y ↔ (C*side (sixRepeat β b*M)*bits (sixRepeat β b*M),sixPeak (sixRepeat β b*M),s) ∈ A := by
  have pos := Nat.mul_pos (sixRepeat_pos β b) hM
  have hu := six_side_pos pos
  have hl := (six_bits pos).1
  have hk : 0 < sixPeak (sixRepeat β b*M) := Nat.mul_pos (by decide) (rows_pos pos)
  have r := six_result hM hb hβ
  exact p.separates (D := fun H => H = {5,6,7,12,24,48}) (Y := Y)
    (Nat.mul_pos (Nat.mul_pos hc hu) hl) r.2.1 r.1 sep (fun y => r.2.2.1 (hy y))
    (fun k => r.2.2.2 (hn k)) (six_sep hu hl hk hc large)

theorem threeTest {M V b C : ℕ} {β : ℝ} {F : Formula M V}
    {Y : Prop} {A : Set Query} {s : FormulaTable}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 299*64 < C*fraction β 32 b)
    (sep : SeparatesOn (fun H => H = {5,6,32}) A)
    (p : Represents s (F.replicate (repeats β b))) :
    Y ↔ (C*side (repeats β b*M),ThreePadding.peak (repeats β b*M),three (repeats β b*M) s) ∈ A := by
  exact threeFromJobs hM hb hβ hy hn hc large sep
    (three_correct p (Nat.mul_pos (repeats_pos hβ b) hM))

theorem sixTest {M V b C : ℕ} {β : ℝ} {F : Formula M V}
    {Y : Prop} {A : Set Query} {s : FormulaTable}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 540*48 < C*fraction β 32 b)
    (sep : SeparatesOn (fun H => H = {5,6,7,12,24,48}) A)
    (p : Represents s (F.replicate (sixRepeat β b))) :
    Y ↔ (C*side (sixRepeat β b*M)*bits (sixRepeat β b*M),sixPeak (sixRepeat β b*M),
      six (sixRepeat β b*M) s) ∈ A := by
  exact sixFromJobs hM hb hβ hy hn hc large sep
    (six_correct p (Nat.mul_pos (sixRepeat_pos β b) hM))

end DSA.Hardness.Wire.Fixed
