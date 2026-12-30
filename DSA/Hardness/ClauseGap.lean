/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Clause
public import DSA.Hardness.OccurrenceGap
public import CslibFrontier.Logics.Propositional.CNF.UnsatVal

@[expose] public section

/-!
## The constant-gap CNF promise with bounded occurrence

Use the width and unsatisfiability inequalities returned by the
constant-gap MAX-3SAT reduction. For gaps at most one half, the
conversion to three positions loses nothing. The only loss comes
from the additional implication clauses in the copying graph.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL Finset

variable {φ : CNF ℕ} {β : ℝ} {D : ℕ}

theorem count_eq (hw : Width φ) (a : Fin (nvars φ) → Bool) :
    ((formula φ).violated a).card = (normalize φ).countUnsat (restore φ a) := by
  rw [CNF.countUnsat_eq_card]
  refine congrArg Finset.card ?_
  ext c
  change c ∈ _ ↔ c ∈ univ.filter (fun j : Fin (clauses φ) =>
    ((normalize φ).get j).eval (restore φ a) = false)
  rw [Formula.violated,mem_filter,mem_filter]
  refine and_congr_right (fun _ => ?_)
  rw [← Bool.not_eq_true,holds a c hw,not_exists]

theorem conflict_count (σ : ℕ → Bool) : conflict.countUnsat σ = 1 := by
  cases h : σ 0 <;> simp [CNF.countUnsat,conflict,h]

theorem normalize_bad (hβ : β ≤ 1/2) (h : β ≤ φ.unsatVal) (σ : ℕ → Bool) :
    β*clauses φ ≤ (normalize φ).countUnsat σ := by
  unfold clauses normalize
  split
  · rw [conflict_count,show conflict.length = 2 from rfl,Nat.cast_ofNat,Nat.cast_one]
    exact (le_div_iff₀ zero_lt_two).mp hβ
  split
  · subst φ
    rw [(CNF.unsatVal_eq_zero_iff ([] : CNF ℕ)).mpr ⟨fun _ => true,rfl⟩] at h
    exact (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  · have pos : 0 < φ.length := List.length_pos_of_ne_nil (by assumption)
    exact (le_div_iff₀ (Nat.cast_pos.mpr pos)).mp (h.trans (φ.unsatVal_le σ))

theorem bad (hw : Width φ) (hβ : β ≤ 1/2) (h : β ≤ φ.unsatVal)
    (a : Fin (nvars φ) → Bool) :
    β*clauses φ ≤ ((formula φ).violated a).card := by
  rw [count_eq hw]
  exact normalize_bad hβ h _


variable (G : Occurrence.Graph (formula φ) D)

theorem copy_bounds :
    0 < clauses φ + clauses φ*3*D ∧
    clauses φ + clauses φ*3*D ≤ (φ.length+1)*(1+3*D) := by
  obtain ⟨hl,hu⟩ := clause_bounds φ
  exact ⟨by omega,(Occurrence.count _ _).le.trans (Nat.mul_le_mul_right _ hu)⟩

theorem copy_sat (hw : Width φ) :
    (∃ b, G.copy.Satisfies b) ↔ φ.Satisfiable :=
  G.sat_iff.trans (sat_iff hw)

theorem copy_bad (hw : Width φ) (hβ : β ≤ 1/2) (h : β ≤ φ.unsatVal)
    (b : Fin (clauses φ*3) → Bool) :
    β / (1 + 3*(D : ℝ)) * ((clauses φ + clauses φ*3*D : ℕ) : ℝ) ≤
      (G.copy.violated b).card :=
  G.bad (bad hw hβ h) b

/-- Input the two conclusions of the MAX-3SAT promise, with unsatisfied
fraction β in the no case. The number of clauses is positive even on
degenerate inputs. The denominator of the gap is the occurrence bound. -/
theorem bridge {Y : Prop} (hβ : β ≤ 1/2)
    (hy : Y → Width φ ∧ φ.Satisfiable) (hn : ¬Y → Width φ ∧ β ≤ φ.unsatVal) :
    0 < clauses φ + clauses φ*3*D ∧
    clauses φ + clauses φ*3*D ≤ (φ.length+1)*(1+3*D) ∧
    G.copy.Bounded (1+3*D) ∧
    (Y → ∃ b, G.copy.Satisfies b) ∧
    (¬Y → ∀ b, β / (1 + 3*(D : ℝ)) * ((clauses φ + clauses φ*3*D : ℕ) : ℝ) ≤
      (G.copy.violated b).card) := by
  obtain ⟨hp,hl⟩ := copy_bounds (φ := φ) (D := D)
  exact ⟨hp,hl,G.bounded,fun y => (copy_sat G (hy y).1).mpr (hy y).2,
    fun n => copy_bad G (hn n).1 hβ (hn n).2⟩

end DSA.Hardness.Triples.ClauseInput
