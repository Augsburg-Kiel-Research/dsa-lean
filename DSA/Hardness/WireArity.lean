/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAritySchedule
public import DSA.Hardness.WireRestricted
public import DSA.Hardness.WireSource
public import DSA.Hardness.ArityCountPower

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

open ComputableInPolyTime

def few (t : ℕ) (H : Finset ℕ) := H.card ≤ 11*t+6

namespace Odd
open ArityPadding

def query (t n C : ℕ) (φ : CNF ℕ) : Query :=
  (C * side t (n*count φ), ArityPadding.peak t (n*count φ), aritySchedule t n φ)

theorem poly_odd {m : CNF ℕ → ℕ} {a k : ℕ → ℕ} {l : CNF ℕ → List Job} (C : ℕ)
    (hm : ComputableInPolyTime m encCNF encUnary)
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hl : ComputableInPolyTime l encCNF (encList encJob)) :
    ComputableInPolyTime (fun φ => (C*a (m φ),k (m φ),l φ)) encCNF encQuery :=
  poly_combine (unary_mul' (const C) (ha.comp hm)) (hk.comp hm) hl

theorem poly_query (t n C : ℕ) :
    ComputableInPolyTime (query t n C) encCNF encQuery :=
  poly_odd C (poly_repeatedCount n) (poly_side t) (ArityPadding.poly_peak t) (poly_aritySchedule t n)

noncomputable def copies (t : ℕ) (b : ℚ) := repeats t (adjusted b) incidence
noncomputable def factorD (t : ℕ) (b : ℚ) := ArityPadding.multiplier t (adjusted b) incidence

theorem separate_formula (t : ℕ) {M V ρ : ℕ} {β : ℝ} {Y : Prop} {A : Set Query}
    {F : Formula M V} (hM : 0 < M) (hb : F.Bounded ρ) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (sep : SeparatesOn (few t) A) {s : FormulaTable}
    (hs : Represents s (F.replicate (repeats t β ρ))) :
    let n := repeats t β ρ
    let C := ArityPadding.multiplier t β ρ
    Y ↔ (C * side t (n*M),ArityPadding.peak t (n*M),assemble t (n*M) s) ∈ A := by
  intro n C
  have b := result t hM hb hβ
  have k := ArityPadding.multiplier_spec t hβ ρ
  have hd := Nat.mul_pos k.1 (ArityPadding.scale t (n*M)).pos
  have lt := ArityPadding.separation t (n*M) k.1 k.2
  have print := assemble_correct t hs
  exact print.separates (D := few t) (Y := Y) hd b.2.1 b.1 sep
    (fun y => b.2.2.2.1 (hy y)) (fun k => b.2.2.2.2 (hn k)) lt

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem correct (t : ℕ) {A : Set Query} (sep : SeparatesOn (few t) A) (φ : CNF ℕ) :
    let n := copies t b
    let C := factorD t b
    let x := query t n C (f φ)
    (φ.Satisfiable ↔ x ∈ A) ∧ x.1^(t+2) ≤ C^(t+2)*factor t*(n*count (f φ)) := by
  intro n C x
  have hM := (count_bounds (f φ)).1
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have hn : 0 < n := repeats_pos t (adjusted b) incidence
  have pos := Nat.mul_pos hn hM
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  have suff := separate_formula t hM (occurrence (f φ)) hp v.2.2.2.1 v.2.2.2.2 sep
    (repeatedSource_represents (repeats t (adjusted b) incidence) (f φ))
  refine ⟨?_,accuracy t pos C⟩
  dsimp only [x,query,n,C,copies,factorD,aritySchedule]
  exact suff

theorem size (t : ℕ) {A : Set Query} (sep : SeparatesOn (few t) A) :
    let n := copies t b
    let C := factorD t b
    ∃ K : ℕ, 0 < K ∧ ∀ φ : CNF ℕ,
      (query t n C (f φ)).1^(t+2) ≤ K * (inputSize φ+1)^p := by
  intro n C
  let c := C^(t+2)*factor t*n
  refine ⟨c*((L+1)*incidence)+1,Nat.succ_pos _,?_⟩
  intro φ
  have high : (f φ).length ≤ L*(inputSize φ+1)^p :=
    (h.size φ).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) _) _))
  have pos : 0 < (inputSize φ+1)^p := by positivity
  have inc : (f φ).length+1 ≤ (L+1)*(inputSize φ+1)^p := by
    rw [Nat.succ_mul]
    omega
  calc
    _ ≤ _ := (correct h t sep φ).2
    _ = c*count (f φ) := (Nat.mul_assoc _ n _).symm
    _ ≤ c*(((L+1)*(inputSize φ+1)^p)*incidence) :=
      Nat.mul_le_mul_left c ((count_bounds _).2.trans (Nat.mul_le_mul_right _ inc))
    _ = c*((L+1)*incidence)*(inputSize φ+1)^p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end Odd
end DSA.Hardness.Wire
