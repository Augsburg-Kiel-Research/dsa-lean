/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFillTransfer
public import DSA.Hardness.WireNear

@[expose] public section

namespace DSA.Hardness.Wire.Fill
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private theorem peak_bound {f : CNF ℕ → CNF ℕ} {q : ℕ} (near : Near f q) :
    ∃ B : ℕ, 0 < B ∧ ∀ φ : CNF ℕ, ClauseInput.peak (f φ) ^ 1 ≤
      B * inputSize φ * (Nat.clog 2 (inputSize φ))^(q+1) := by
  obtain ⟨B,hB,he⟩ := near.peak 0
  exact ⟨B,hB,fun φ => he φ⟩

/-- Adding the unit jobs leaves the peak size estimate unchanged. -/
theorem peak_image {f : CNF ℕ → CNF ℕ} {L p q : ℕ} {b : ℚ}
    (h : GapMap f L p b) (near : Near f q) :
    ImageBound Separates (fun x => x.2.1) 1 (q+1) := by
  let C := multiplier L p b
  obtain ⟨B,hB,he⟩ := peak_bound near
  exact ⟨_,poly_reduce C h.time,fun _ sep =>
    ⟨fun φ => (reduction h sep φ).2.1,B,hB,fun φ => he φ⟩⟩

end DSA.Hardness.Wire.Fill
