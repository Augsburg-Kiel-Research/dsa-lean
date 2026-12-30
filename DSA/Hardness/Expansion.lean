/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ExpansionTower
public import DSA.Hardness.ExpansionTable
public import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
## Explicit constant-degree graphs on the occurrence fibers

For the uncontracted tower the degree is at least four and the
spectral expansion at most two fifths. Every minority set therefore
sends at least its cardinality in darts to the complement. Retain
these darts under contraction, without needing any spectral estimate
for the contracted graph.
-/

namespace DSA.Hardness.Expansion
open Cslib Cslib.RotationMap Finset Triples

theorem of_spectral {n d : ℕ} (G : RotationMap (Fin n) (Fin d))
    (hd : 4 ≤ d) (hs : G.spectralExpansion ≤ 2/5) :
    Expands G.rot_involutive.toPerm := by
  intro S h
  have eq : crossing G.rot_involutive.toPerm S = G.interedges S Sᶜ := by
    ext x
    simp only [crossing, mem_filter, mem_univ, true_and, mem_interedges, mem_compl]
    rfl
  rw [eq]
  have low := G.le_card_interedges_compl_of_two_mul_card_le h
  rw [Fintype.card_fin] at low
  have h₁ : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (2 : ℝ) ≤ (1-G.spectralExpansion)*d := by
    calc
      _ ≤ (1-2/5 : ℝ)*4 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) h₁ (by norm_num) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) S.card)
  exact_mod_cast (show (S.card : ℝ) ≤ (G.interedges S Sᶜ).card by linarith)

def sequence : Sequence radix branching where
  radix := by decide
  next i := (indexed i).rot_involutive.toPerm
  sym i := (indexed i).rot_involutive
  expands i := of_spectral (indexed i) (by decide) (indexed_le i)

theorem degree_eq : degree = 257^12 := by decide

/-- Assign the arithmetic construction to each variable independently. -/
def graph {M V : ℕ} (F : Formula M V) : Occurrence.Graph F degree :=
  sequence.graph F

end DSA.Hardness.Expansion
