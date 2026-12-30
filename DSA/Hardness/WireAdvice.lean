/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireCertificate
public import DSA.Hardness.WireParametric
public import DSA.Hardness.WireFillPromise

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace Advice

/-!
## An instance accompanied by an optimal packing of its relaxation

The only additional fields are the cutoff and the list of bottom
addresses. Pieces are in job order. No hidden ordering or numbering
of the formula is part of the certificate.
-/

inductive Mode where
  | short
  | logarithmic
  | halves

def cutoff : Mode → ℕ → ℕ
  | .short, M | .halves, M => 210*Basic.bits M+1
  | .logarithmic, M => 211*Nat.clog 2 (Basic.peak M)

def proofList : Mode → ℕ → ℕ → List Job → List ℕ → Prop
  | .short, K, c, s, b | .logarithmic, K, c, s, b =>
    Certificate K (pieces c s) b
  | .halves, K, c, s, b => Certificate (2*K) (Wire.halves c s) b

abbrev Input := Query × ℕ × List ℕ
abbrev extra := encProd encNat (encList encNat)
abbrev encoding := encProd encQuery extra
def accuracy (z : Input) := z.1.1

def supplied (kind : Mode) (z : Input) : Prop :=
  (∃ M, 0 < M ∧ z.1.2.1 = Basic.peak M ∧ z.2.1 = cutoff kind M) ∧
  proofList kind z.1.2.1 z.2.1 z.1.2.2 z.2.2

structure Correct (kind : Mode) (full : Bool) (z : Input) : Prop where
  proper : Proper z.1.2.2
  positive : 0 < accuracy z
  domain : if full then Fill.Valid z.1 else Valid z.1
  supplied : Advice.supplied kind z

def Separates (kind : Mode) (full : Bool) (A : Set Input) : Prop :=
  ∀ z, ∀ h : Correct kind full z,
    ((read z.1.2.2 h.proper).Feasible z.1.2.1 → z ∈ A) ∧
    (z ∈ A → (read z.1.2.2 h.proper).Feasible ((1+1/(accuracy z : ℝ))*z.1.2.1))

variable {kind : Mode} {full : Bool} {α : Type} {out : α ↪ List Bool}

theorem lift_test {t : Query × α → Bool}
    (h : ComputableInPolyTime t (encProd encQuery out) encBool) :
    ComputableInPolyTime (fun z : Input × α => t (z.1.1,z.2)) (encProd encoding out) encBool := by
  open ComputableInPolyTime in
    exact h.comp ((fst encoding out).fst'.prod (snd encoding out))

theorem tests_value {v : Input → Ratio}
    (good : ∀ x : Input, ∀ hx : Correct kind full x, 0 < (v x).2 ∧
      ValueEstimate (read x.1.2.2 hx.proper) (1+1/(accuracy x : ℝ)) (value (v x))) :
    Parametric.TestsFor encoding (Separates kind full) encRatio v := by
  refine ⟨_,lift_test poly_valueTest,?_⟩
  intro x hx
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := good x hx
  have eq : valueTest x.1 (v x) = true ↔ value (v x) ≤ (1+1/(accuracy x : ℝ))*x.1.2.1 :=
    checkValue_iff hx.positive _ _ pos
  exact ⟨fun h => eq.mpr (bound _ h),fun h => ⟨y,fit.mono (eq.mp h)⟩⟩

theorem tests_placement {y : Input → List Ratio}
    (good : ∀ x : Input, ∀ hx : Correct kind full x, (∀ v ∈ y x, 0 < v.2) ∧
      ∃ H, (read x.1.2.2 hx.proper).Approx (1+1/(accuracy x : ℝ)) (placement x.1.2.2 (y x)) H) :
    Parametric.TestsFor encoding (Separates kind full) encPlacement y := by
  refine ⟨_,lift_test poly_placementTest,?_⟩
  intro x hx
  obtain ⟨pos,H,fit,bound⟩ := good x hx
  have eq : placementTest x.1 (y x) = true ↔ ∀ i, placement x.1.2.2 (y x) i +
      (read x.1.2.2 hx.proper).height i ≤ (1+1/(accuracy x : ℝ))*x.1.2.1 := by
    simpa only [placementTest,read,accuracy,Rat.cast_natCast] using
      checkPlacement_iff hx.positive x.1.2.1 x.1.2.2 (y x) pos
  constructor
  · intro h
    exact eq.mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.1.2.2 (y x),?_,fit.bottom,eq.mp h,fit.sep⟩
    positivity

end Advice
end DSA.Hardness.Wire
