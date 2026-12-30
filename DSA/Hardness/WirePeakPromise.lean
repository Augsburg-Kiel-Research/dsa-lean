/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireSharp
public import DSA.Hardness.WireFixedNear

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


/-!
## Peak promises without an approximation guarantee

The only obligation is to distinguish the two stated cases. The
machine can answer arbitrarily throughout the gap. A witness records
the actual output list, and one size bound common to all tests.
-/

namespace PeakProblem

def separates (D : ℕ → Finset ℕ → Prop) (cut : ℕ → ℝ) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ h : Proper x.2.2, 2 ≤ x.2.1 → (read x.2.2 h).peak = x.2.1 →
    D x.2.1 (palette x.2.2) →
    ((read x.2.2 h).Feasible x.2.1 → x ∈ A) ∧
    ((∀ H, (read x.2.2 h).Feasible H → cut x.2.1 ≤ H) → x ∉ A)

structure Cases (D : ℕ → Finset ℕ → Prop) (cut : ℕ → ℝ) (Y : Prop) (x : Query) : Prop where
  proper : Proper x.2.2
  low : 2 ≤ x.2.1
  peak : (read x.2.2 proper).peak = x.2.1
  domain : D x.2.1 (palette x.2.2)
  yes : Y → (read x.2.2 proper).Feasible x.2.1
  no : ¬Y → ∀ H, (read x.2.2 proper).Feasible H → cut x.2.1 ≤ H

variable {D : ℕ → Finset ℕ → Prop} {cut : ℕ → ℝ} {q : ℕ}

theorem Cases.correct {φ : CNF ℕ} {x : Query} {A : Set Query}
    (c : Cases D cut φ.Satisfiable x) (h : separates D cut A) :
    φ ∈ SAT ↔ x ∈ A := by
  obtain ⟨yes,no⟩ := h x c.proper c.low c.peak c.domain
  exact ⟨fun y => yes (c.yes y),fun mem => by
    by_contra hy
    exact no (c.no hy) mem⟩

def Reduction (D : ℕ → Finset ℕ → Prop) (cut : ℕ → ℝ) (q : ℕ) :=
  ∃ r : CNF ℕ → Query, ComputableInPolyTime r encCNF encQuery ∧
    (∀ φ, Cases D cut φ.Satisfiable (r φ)) ∧
    ∃ B : ℕ, 0 < B ∧ ∀ φ, (r φ).2.1 ≤ B*inputSize φ*(Nat.clog 2 (inputSize φ))^q

theorem Reduction.bounds (r : Reduction D cut q) :
    (∀ A : Set Query, separates D cut A → NPHard encQuery A) ∧
    SharpRate (PeakBudget (separates D cut)) 1 q := by
  obtain ⟨f,hf,g,B,hB,h⟩ := r
  constructor
  · intro A sep
    exact CookLevin.SAT_npHard.trans ⟨f,hf,fun φ => (g φ).correct sep⟩
  · apply ImageBound.sharpRate _ (by decide)
    exact ⟨f,hf,fun _ sep => ⟨fun φ => (g φ).correct sep,B,hB,fun φ => by
      simpa only [pow_one] using h φ⟩⟩

theorem from_count {r : CNF ℕ → Query} {f : CNF ℕ → CNF ℕ}
    (near : Near f q) (hr : ComputableInPolyTime r encCNF encQuery)
    {a : ℕ} (g : ∀ φ, Cases D cut φ.Satisfiable (r φ) ∧ (r φ).2.1 ≤ a*ClauseInput.count (f φ)) :
    Reduction D cut q := by
  obtain ⟨E,h⟩ := near.count
  refine ⟨r,hr,fun φ => (g φ).1,a*E+1,Nat.succ_pos _,fun φ => ?_⟩
  calc
    _ ≤ _ := (g φ).2.trans (Nat.mul_le_mul_left _ (h φ))
    _ = a*E*inputSize φ*(Nat.clog 2 (inputSize φ))^q := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end PeakProblem
end DSA.Hardness.Wire
