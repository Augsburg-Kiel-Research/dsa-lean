/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Randomized

@[expose] public section

/-!
# Success on explicit random tapes

Test the encoded output of the machine by the answer relation. The
machine must halt on every tape of the indicated length, including
those outside the event counted towards the two-thirds guarantee.
-/

namespace DSA.Hardness.Randomized
open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

variable {α β : Type} {e : α ↪ List Bool} {out : β ↪ List Bool}
  {t : α → ℕ} {program : α → ProbComp β}

theorem success_tapes (h : ComputesInTimeOn e out t program) :
    ∃ (k : ℕ) (σ : Type) (_ : Finite σ) (M : Turing.MultiTapePTM k Bool σ),
      ∀ x, (∀ tape : List Bool, tape.length = t x →
          (M.runClosedConfigFromCoins tape (M.initialConfig (e x))).tapes.state = none) ∧
        ∀ good : β → Prop, Success (program x) good ↔
          (2/3 : ℝ≥0∞) ≤ (BitString.uniformList (t x)).toOuterMeasure
            {tape | ∃ y, good y ∧ out y = M.runClosedCoins tape (e x)} := by
  obtain ⟨k,σ,fin,M,run⟩ := coin_tapes h
  refine ⟨k,σ,fin,M,fun x => ⟨(run x).2,?_⟩⟩
  intro good
  let event := out '' {y | good y}
  have eq := congrArg (fun p => PMF.toOuterMeasure p event) (run x).1
  simp only [PMF.toOuterMeasure_map_apply] at eq
  have same : out ⁻¹' event = {y | good y} := Set.preimage_image_eq _ out.injective
  rw [same] at eq
  unfold Success
  rw [eq]
  rfl

theorem Decides.tapes {A : Set α} {μ : α → ℕ} {T : TimeTransfer.Time}
    (h : Decides A e μ T) :
    ∃ (k : ℕ) (σ : Type) (_ : Finite σ) (M : Turing.MultiTapePTM k Bool σ),
      ∀ x, let fuel := T (μ x) (e x).length
           (∀ tape : List Bool, tape.length = fuel →
             (M.runClosedConfigFromCoins tape (M.initialConfig (e x))).tapes.state = none) ∧
           (2/3 : ℝ≥0∞) ≤ (BitString.uniformList fuel).toOuterMeasure
             {tape | ∃ b : Bool, (x ∈ A ↔ b = true) ∧ encBool b = M.runClosedCoins tape (e x)} := by
  obtain ⟨_,machine,ok⟩ := h
  obtain ⟨k,σ,fin,M,run⟩ := success_tapes machine
  exact ⟨k,σ,fin,M,fun x => ⟨(run x).1,((run x).2 _).mp (ok x)⟩⟩

end DSA.Hardness.Randomized
