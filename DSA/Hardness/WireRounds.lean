/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireRoundsGap

@[expose] public section

/-!
# Binary reductions to Round-SAP and Round-UFP

The lower bound uses only the load constraints, while completeness
supplies contiguous addresses. The accuracy denominator is the same
function of the original CNF size for both choices of demands.
-/

namespace DSA.Hardness.Wire.Round
open Triples ClauseInput Cslib.Logic.PL

theorem reduction (two : Bool) {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}
    (h : GapMap f L p b) {A : Set Query} (sep : Separates two A) (φ : CNF ℕ) :
    let C := multiplier L p b
    let x := reduce two f C φ
    Valid two x ∧ (φ.Satisfiable ↔ x ∈ A) ∧ inputSize φ ≤ scale C x ∧ scale C x < 2*inputSize φ := by
  intro C x
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  have table : Represents (sourceTable (f φ)) (source (f φ)) :=
    ⟨sourceTable_length _,sourceTable_eq _⟩
  obtain ⟨hd,bound,lo,hi,lt⟩ := margin two h φ
  have ok := formula_gap two (count_bounds (f φ)).1 (occurrence (f φ)) hp
    v.2.2.2.1 v.2.2.2.2 sep table hd bound lt
  exact ⟨ok.1,ok.2,lo,hi⟩

variable {two : Bool} {v : Query → ℕ}

theorem Good.of_sap (h : ∀ x : Query, ∀ hx : Valid two x,
    (path x.2.2 hx.proper).RoundSAP (v x) (capacity two) ∧
    ∀ n, (path x.2.2 hx.proper).RoundSAP n (capacity two) →
      (v x : ℝ) ≤ (1+1/(x.1 : ℝ))*n) : Good two v :=
  fun x hx => ⟨(h x hx).1.ufp,(h x hx).2⟩

theorem Good.of_ufp (h : ∀ x : Query, ∀ hx : Valid two x,
    (path x.2.2 hx.proper).RoundUFP (v x) (capacity two) ∧
    ∀ n, (path x.2.2 hx.proper).RoundUFP n (capacity two) →
      (v x : ℝ) ≤ (1+1/(x.1 : ℝ))*n) : Good two v :=
  fun x hx => ⟨(h x hx).1,fun n a => (h x hx).2 n a.ufp⟩

end DSA.Hardness.Wire.Round
