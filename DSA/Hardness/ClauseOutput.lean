/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Expansion
public import DSA.Hardness.ClauseGap
public import DSA.Hardness.Basic
public import DSA.Hardness.Threshold

@[expose] public section

/-!
# From a width-three CNF list to the timed DSA instance

There is no graph, occurrence bound or numbering assumption on the
input list. The instance is independent of the source gap. Both the
degree and the incidence bound are absolute constants.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL

def incidence := 1+3*Expansion.degree

def count (φ : CNF ℕ) := clauses φ + clauses φ*3*Expansion.degree

def source (φ : CNF ℕ) : Formula (count φ) (clauses φ*3) :=
  (Expansion.graph (formula φ)).copy

noncomputable def adjusted (β : ℝ) := β / (1+3*(Expansion.degree : ℝ))

theorem count_bounds (φ : CNF ℕ) :
    0 < count φ ∧ count φ ≤ (φ.length+1)*incidence :=
  copy_bounds (φ := φ) (D := Expansion.degree)

theorem occurrence (φ : CNF ℕ) : (source φ).Bounded incidence :=
  (Expansion.graph (formula φ)).bounded

theorem positive {β : ℝ} (h : 0 < β) : 0 < adjusted β :=
  Occurrence.positive Expansion.degree h

def output (φ : CNF ℕ) := Basic.output (source φ) (count_bounds φ).1
def peak (φ : CNF ℕ) := Basic.peak (count φ)

noncomputable def coefficient (β : ℝ) := fraction (adjusted β) 63 incidence / 15120

theorem coefficient_pos {β : ℝ} (h : 0 < β) : 0 < coefficient β :=
  div_pos (fraction_pos (positive h) (by decide : 0 < 63) incidence) (by norm_num)

variable {φ : CNF ℕ} {Y : Prop} {β : ℝ}

theorem feasible (hw : Width φ) :
    (output φ).input.Feasible (peak φ) ↔ φ.Satisfiable :=
  (Basic.feasible_iff (F := source φ) (count_bounds φ).1).trans
    (copy_sat (Expansion.graph (formula φ)) hw)

theorem promised (hβ : 0 < β) (le : β ≤ 1/2)
    (hy : Y → Width φ ∧ φ.Satisfiable) (hn : ¬Y → Width φ ∧ β ≤ φ.unsatVal) :
    GridPadding.Gap (output φ) (peak φ) (coefficient β) Y (¬Y) := by
  obtain ⟨_,_,_,yes,no⟩ := bridge (Expansion.graph (formula φ)) le hy hn
  exact ⟨Basic.exact_peak (source φ) (count_bounds φ).1,
    fun h => (yes h).elim fun _ ha =>
      Basic.yes (F := source φ) (count_bounds φ).1 ha,
    fun h => Basic.gap (F := source φ) (count_bounds φ).1 (occurrence φ) (positive hβ) (no h)⟩

end DSA.Hardness.Triples.ClauseInput
