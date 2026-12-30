/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectParams
public import DSA.PropagationDefs

@[expose] public section

namespace DSA.Project

/-! The depth hypothesis counts positions, not requests. A monotone map
from rational times to part numbers describes the partition. Part
numbers can skip values and no bound on their maximum is assumed. -/

open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

def position (X : Instance ι) (y : ι → ℝ) (i : ι) : ℝ × ℝ :=
  (y i,y i+X.height i)

def AddressDepth (X : Instance ι) (y : ι → ℝ) (A : Finset ι) (q : ℕ) :=
  ∀ x : ℝ, ((A.image (position X y)).filter fun I => I.1 ≤ x ∧ x < I.2).card ≤ q

variable [Fintype ι] [DecidableEq ι]

def medium (X : Instance ι) (p : Params) (bad : Finset ι) (part : ℚ → ℕ) (k : ℕ) :=
  univ.filter fun i => i ∉ bad ∧ p.h < X.height i ∧ X.height i ≤ p.η ∧ part (X.start i) = k

structure Partition (X : Instance ι) (p : Params) (y : ι → ℝ) where
  bad : Finset ι
  nonlarge : ∀ i ∈ bad, X.height i ≤ p.η
  peak : ∀ t, ∑ i ∈ X.live t ∩ bad, X.height i ≤ 3*p.b
  part : ℚ → ℕ
  mono : Monotone part
  stays : ∀ i ∉ bad, X.height i ≤ p.η → ∀ t, X.Active i t → part t = part (X.start i)
  bound : ∀ k, AddressDepth X y (medium X p bad part k) p.q

def tiny (X : Instance ι) (p : Params) := univ.filter fun i => X.height i ≤ p.h
def rest (X : Instance ι) (p : Params) := univ.filter fun i => ¬ X.height i ≤ p.h

variable {X : Instance ι} {p : Params} {i : ι}

omit [DecidableEq ι] in
theorem mem_tiny : i ∈ tiny X p ↔ X.height i ≤ p.h := by simp [tiny]

omit [DecidableEq ι] in
theorem mem_rest : i ∈ rest X p ↔ p.h < X.height i := by simp [rest]

theorem mem_medium {bad : Finset ι} {part : ℚ → ℕ} {k : ℕ} :
    i ∈ medium X p bad part k ↔ i ∉ bad ∧ p.h < X.height i ∧ X.height i ≤ p.η ∧
      part (X.start i) = k := by simp [medium]

end

end DSA.Project
