/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.CertifiedSweep
public import DSA.SweepTinySolver

@[expose] public section

/-!
# Unrestricted storage allocation

Theorem 1 of Jansen and Mömke, [Hexagon 2612.11505v1](https://hexagonmath.org/2612.11505v1).

The same deterministic machine works for all rational inputs and all
rational accuracies in (0,1]. It outputs one rational bottom per input
label, in input order.
The height comparison allows arbitrary real competitors. For integral
heights the output bottoms of this same machine are integers.
-/

namespace DSA
open Machine
open Turing.MultiTapeTM

/-- The bit-string function implemented by the machine. -/
def allocate : Tape → Tape :=
  SweepTape.algorithm Boxing.Layers.solve (SweepTape.assemble Tiny.solve)

theorem allocate_correct : Correct allocate :=
  SweepTape.algorithm_correct SweepTape.certifiedPacking
    (SweepTape.compression Tiny.solve_spec) SweepTape.comparison

theorem allocate_time : EPTASCost parameter allocate :=
  SweepTape.algorithm_time Boxing.Layers.solve_time (SweepTape.assemble_time Tiny.solve_time)

/-- Unrestricted deterministic EPTAS, including time, space and integral output. -/
theorem unrestricted_storage_allocation : Unrestricted :=
  ⟨allocate,allocate_correct,allocate_time⟩

/-- Unfold the output guarantee against every competing packing. -/
theorem allocate_spec {n : ℕ} (X : Instance (Fin n)) (ε : ℚ)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ (y : Fin n → ℚ) (C : ℚ),
      allocate (input ε X) = output y ∧
      X.Fits (fun i => (y i : ℝ)) C ∧
      (∀ (v : Fin n → ℝ) (H : ℝ), X.Fits v H → (C : ℝ) ≤ (1+ε)*H) ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, y i = b) := by
  obtain ⟨y,C,h,⟨hc,ha⟩,hi⟩ := allocate_correct n X ε hε h1
  exact ⟨y,C,h,hc,fun v H hv => ha H ⟨v,hv⟩,hi⟩

end DSA
