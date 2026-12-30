/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireConclusions
public import DSA.Hardness.WireGridNear
public import DSA.Hardness.WireFillNear

@[expose] public section

/-!
# Sharp exponents for peak and accuracy with a near-linear gap source

A single gap reduction with at most O(S log^q S) output clauses suffices
for all seven conclusions. Each conclusion quantifies over binary solvers
whose output admits a polynomial-time test of the stated promise.
The running time may include any polynomial factor in binary input length.

The first four bounds use the peak K. The last three use the accuracy
denominator d, where the approximation factor is 1 + 1/d. The logarithmic
loss for each construction is recorded separately from the exponent
in the satisfiability assumption.
-/

namespace DSA.Hardness.Wire
open Triples.ClauseInput Cslib.Complexity Filter Asymptotics

/-- The gap and the size bound must hold for the same map. -/
def NearSource (q : ℕ) : Prop :=
  ∃ f L p b, GapMap f L p b ∧ Near f q

/-- A binary solver with exponential part bounded by two to the power
of the given function of the selected parameter. -/
def MeasuredBudget (sep : Set Query → Prop) (measure : Query → ℕ) (u : ℕ → ℝ) : Prop :=
  ∃ (α : Type) (out : α ↪ List Bool) (solve : Query → α),
    TestsFor sep out solve ∧ Bit.Exp solve encQuery out (u ∘ measure)

abbrev PeakBudget (sep : Set Query → Prop) := MeasuredBudget sep (fun x => x.2.1)

/-- For a parameter k, the excluded exponents are O(k^e) for every
0 ≤ e < n under SH, and o(k^n / log^(q+a) k) under LogHard a. -/
structure SharpRate (budget : (ℕ → ℝ) → Prop) (n q : ℕ) : Prop where
  power : SH → ∀ {e : ℝ}, 0 ≤ e → e < n → ∀ {u : ℕ → ℝ},
    u =O[atTop] TimeTransfer.power e → ¬ budget u
  logarithmic : ∀ {a : ℝ}, 0 ≤ a → TimeTransfer.LogHard nativeTime a → ∀ {u : ℕ → ℝ},
    u =o[atTop] (fun k : ℕ => (k : ℝ)^n / (TimeTransfer.lg k)^((q : ℝ)+a)) → ¬ budget u

theorem SharpRate.saving {budget : (ℕ → ℝ) → Prop} {n q : ℕ}
    (b : SharpRate budget n q) (sh : SH) {η : ℝ} (pos : 0 < η) (upper : η ≤ n)
    {u : ℕ → ℝ} (hu : u =O[atTop] TimeTransfer.power (n-η)) : ¬ budget u :=
  b.power sh (sub_nonneg.mpr upper) (sub_lt_self _ pos) hu

theorem ImageBound.sharpRate {sep : Set Query → Prop} {ν : Query → ℕ} {n q : ℕ}
    (image : ImageBound sep ν n q) (hn : 0 < n) :
    SharpRate (MeasuredBudget sep ν) n q where
  power := by
    rintro sh e he lt u hu ⟨_,_,_,test,time⟩
    exact image.sh test hn (Bit.native_sh sh) he lt hu time
  logarithmic := by
    rintro a ha log u hu ⟨_,_,_,test,time⟩
    exact image.log test hn (Bit.native_log ha log) ha hu time

/-- Peak exponents for ordinary, constant-load and both grid instances,
followed by accuracy exponents for the cap 11t+6 and two exact palettes. -/
structure Sharp (q : ℕ) : Prop where
  basic : SharpRate (PeakBudget Separates) 1 (q+1)
  filled : SharpRate (PeakBudget Fill.Separates) 1 (q+1)
  small_grid : SharpRate (PeakBudget (SeparatesOn GridProgram.smallPalette)) 1 q
  large_grid : SharpRate (PeakBudget (SeparatesOn GridProgram.largePalette)) 1 (q+1)
  arity : ∀ t, SharpRate (RestrictedBudget (few t)) (t+2) q
  three : SharpRate (RestrictedBudget (fun H => H = {5,6,32})) 2 q
  six : SharpRate (RestrictedBudget (fun H => H = {5,6,7,12,24,48})) 2 (q+2)

theorem sharp {q : ℕ} (h : NearSource q) : Sharp q := by
  obtain ⟨f,L,p,b,gap,near⟩ := h
  exact {
    basic := (near.peak_image gap).sharpRate (by decide)
    filled := (Fill.peak_image gap near).sharpRate (by decide)
    small_grid := (near.small_grid gap).sharpRate (by decide)
    large_grid := (near.large_grid gap).sharpRate (by decide)
    arity := fun t => (near.arity_image gap t).sharpRate (Nat.succ_pos _)
    three := (near.three gap).sharpRate (by decide)
    six := (near.six gap).sharpRate (by decide) }

end DSA.Hardness.Wire
