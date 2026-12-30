/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionObjects
public import DSA.ReductionRoundRecover
public import DSA.SweepCompression

/-!
# Contract for the integer reduction

The construction receives the unary accuracy parameter and the original
records. Recovery receives the same input and the list of rational
addresses supplied for the integer instance. The comparison solution
used in the proof never enters either computation.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine Machine.SweepTape
open Turing.MultiTapeTM

def NominalComparison : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)] {γ : Type} [Fintype γ]
    (X : Instance (Fin n)) (Y : Instance γ) {ε : ℚ},
    0 < ε → ε ≤ 1 → X.peak = 1 →
    Box.Compressed X (tau (Sweep.D (ε/8))) (small X (Sweep.D (ε/8))) Y →
    ∃ (C : ℝ) (y : Labels X (Sweep.D (ε/8)) γ → ℝ),
      (objects X (Sweep.D (ε/8)) Y).Fits y C ∧ ∀ H, X.Feasible H → C ≤ (1+(ε:ℝ)/8)*H

abbrev Source := ℕ × Data
abbrev Construction := Source → List Row
abbrev Recovery := Source × List ℚ → List ℚ
abbrev recoveryCode := encProd roundInputCode outputCode

def request {n : ℕ} (X : Instance (Fin n)) (ε : ℚ) : Source :=
  (Rounding.accuracy ε,ε,Machine.rows X)

def IntegerSpec (build : Construction) (recover : Recovery) : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
    ∃ (m : ℕ) (Z : Instance (Fin m)), 0 < m ∧ m ≤ n ∧
      build (request X ε) = Machine.rows Z ∧
      (∃ h : Fin m → ℕ, Z.Integral h ∧ ∀ i, 0 < h i) ∧
      Z.peak = ↑⌈Z.peak⌉₊ ∧
      (2*⌈Z.peak⌉₊).log2 ≤ 18350088194 * Rounding.accuracy ε * ((Rounding.accuracy ε).log2 + 1) ∧
      (Finset.univ.image Z.height).card ≤
        150323855360001 * Rounding.accuracy ε ^ 2 * ((Rounding.accuracy ε).log2 + 1) ∧
      ∀ (a : ℝ), 0 ≤ a → ∀ (y : Fin m → ℚ) (C : ℝ),
        Z.Approx a (fun i => (y i : ℝ)) C →
        ∃ (z : Fin n → ℚ) (B : ℝ), recover (request X ε,List.ofFn y) = List.ofFn z ∧
          X.Approx (a * (1+ε)) (fun i => (z i : ℝ)) B

def IntegerReduction : Prop :=
  ∃ (build : Construction) (recover : Recovery),
    ComputableInPolyTime build roundInputCode (encList rowCode) ∧
    ComputableInPolyTime recover recoveryCode outputCode ∧
    IntegerSpec build recover

end DSA.Reduction
