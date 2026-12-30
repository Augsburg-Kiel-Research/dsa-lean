/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SourceSizeTransfer
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

@[expose] public section

/-!
# The SAT input to the gap reduction

A clause is charged once even if empty. We allow arbitrary binary
variable names. In the width-three case the size parameter used for
the accuracy can be just the number of input clauses, padded to two.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def inputSize (φ : CNF ℕ) := max 2 φ.to3CNF.length

theorem inputSize_bounds (φ : CNF ℕ) :
    max 2 φ.length ≤ inputSize φ ∧ inputSize φ ≤ max 2 (φ.length+φ.vars.length) := by
  refine ⟨max_le_max le_rfl ?_,max_le_max le_rfl φ.length_to3CNF_le⟩
  rw [CNF.length_to3CNF]
  induction φ with
  | nil => simp
  | cons c φ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem inputSize_width {φ : CNF ℕ} (h : Width φ) :
    inputSize φ = max 2 φ.length := by
  unfold inputSize
  rw [CNF.length_to3CNF]
  congr 1
  induction φ with
  | nil => simp
  | cons c φ ih =>
    have := h c List.mem_cons_self
    have e := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

structure GapMap (f : CNF ℕ → CNF ℕ) (L p : ℕ) (b : ℚ) : Prop where
  positive : 0 < b
  half : b ≤ 1/2
  time : ComputableInPolyTime f encCNF encCNF
  yes : ∀ φ : CNF ℕ, φ.Satisfiable → Width (f φ) ∧ (f φ).Satisfiable
  no : ∀ φ : CNF ℕ, ¬ φ.Satisfiable → Width (f φ) ∧ (b : ℝ) ≤ (f φ).unsatVal
  size : ∀ φ : CNF ℕ, (f φ).length ≤ L*(φ.to3CNF.length+1)^p

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem GapMap.gap (φ : CNF ℕ) :
    GridPadding.Gap (output (f φ)) (peak (f φ)) (coefficient b) φ.Satisfiable (¬φ.Satisfiable) :=
  promised (Rat.cast_pos.mpr h.positive) (by simpa using (Rat.cast_le (K := ℝ)).mpr h.half) (h.yes φ) (h.no φ)

theorem GapMap.call (φ : CNF ℕ) :
    let S := inputSize φ
    let C := multiplier L p b
    let d := C*Nat.clog 2 S
    Bounded (f φ) (S^exponent L p) ∧ 0 < C ∧ S ≤ 2^(d/C) ∧ 2^(d/C) < 2*S ∧
      OneCall (output (f φ)) (peak (f φ)) d φ.Satisfiable := by
  refine transfer (le_max_left _ _) ((h.size φ).trans ?_) h.positive (h.yes φ) (h.no φ)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) _) _)

end DSA.Hardness.Triples.ClauseInput
