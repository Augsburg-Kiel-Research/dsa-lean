/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReservePath
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp

/-!
# Threshold tests and demand maxima

The terminal threshold is written `none` in the transition matrix.
Widths of threshold classes and of releases are constant in one child.
The quantities tested for the old index and the active heights may vary
from slot to slot. Each pair takes its maximum independently.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

def levels (u : Fin D) : K := ((D - u.val : ℕ) : K)

def weight (u : Fin D) : K := levels u * (levels u + 1) / 2

theorem levels_pos (u : Fin D) : (0 : K) < levels u :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt u.isLt)

theorem weight_pos (u : Fin D) : (0 : K) < weight u := by
  have hp := levels_pos (K := K) u
  unfold weight
  positivity

theorem levels_anti {u v : Fin D} (h : u ≤ v) : levels (K := K) v ≤ levels u :=
  Nat.cast_le.mpr (Nat.sub_le_sub_left h _)

theorem levels_le (u : Fin D) : levels (K := K) u ≤ D :=
  Nat.cast_le.mpr (Nat.sub_le _ _)

theorem rate_weight (u : Fin D) (x : K) :
    rate u * x = levels u * (x / weight u) := by
  have h := levels_pos (K := K) u
  change 2 / (levels u + 1) * x = _
  unfold weight
  field_simp

/-- The extra threshold used when everything freezes is above every candidate. -/
def reaches (q : Fin D) : Option (Fin D) → Prop
  | none => True
  | some v => q ≤ v

instance (q : Fin D) (v : Option (Fin D)) : Decidable (reaches q v) := by
  cases v <;> unfold reaches <;> infer_instance

/-- Measured data from a nonempty child, before making another draw. -/
structure Sample (K X T : Type*) (D : ℕ) where
  exposure : Fin D → Option (Fin D) → K
  surviving : Fin D → Fin D → K
  passing : Fin D → Option (Fin D) → Fin D → K
  oldIndex : Fin D → Option (Fin D) → T → K
  charged : Fin D → Option (Fin D) → T → K
  useful : Fin D → Option (Fin D) → T → K
  omitted : Fin D → Option (Fin D) → T → K
  overhang : Fin D → Option (Fin D) → T → K
  freed : Fin D → Fin D → X → K

namespace Sample

variable (b : Sample K X T D) [Fintype X]

/-- These are tests of the sampled widths and pointwise geometric bounds.
They concern a single slot or a single transition, never a path. -/
structure Tests (allowed : Fin D → X → Prop) (e : K) : Prop where
  exposure_nn : ∀ u v, 0 ≤ b.exposure u v
  ascending : ∀ u v, v < u → b.exposure u (some v) = 0
  surviving_nn : ∀ u v, 0 ≤ b.surviving u v
  surviving_le : ∀ u v, b.surviving u v ≤ b.exposure u (some v)
  survives_test : ∀ u v, u < v →
    b.surviving u v / weight v ≤ b.exposure u (some v) / weight u + e / (D + 1 : K)
  passing_test : ∀ u v q, u < q → reaches q v →
    b.passing u v q / weight q ≤ b.exposure u v / weight u + e / (D + 1 : K)
  old_test : ∀ u v t, b.oldIndex u v t ≤ rate u * b.exposure u v + e
  charge_nn : ∀ u v t, 0 ≤ b.charged u v t
  parts : ∀ u v t,
    b.charged u v t ≤ b.useful u v t + b.omitted u v t + b.overhang u v t
  useful_index : ∀ u v t, b.useful u v t ≤ b.oldIndex u v t
  omitted_le : ∀ u v t, b.omitted u v t ≤ e
  overhang_le : ∀ u v t, b.overhang u v t ≤ e
  freed_nn : ∀ u v x, 0 ≤ b.freed u v x
  freed_support : ∀ u v x, ¬ allowed v x → b.freed u v x = 0
  useful_freed : ∀ u v t, b.useful u (some v) t ≤ ∑ x, b.freed u v x

variable {b} {allowed : Fin D → X → Prop} {e : K}

theorem Tests.survives (h : b.Tests allowed e) (he : 0 ≤ e) (u v : Fin D) :
    b.surviving u v / weight v ≤ b.exposure u (some v) / weight u + e / (D + 1 : K) := by
  have he' : 0 ≤ e / (D + 1 : K) := by positivity
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact h.survives_test u v hlt
  · exact (div_le_div_of_nonneg_right (h.surviving_le u u) (weight_pos u).le).trans
      (le_add_of_nonneg_right he')
  · have hz := h.ascending u v hgt
    have hz' := le_antisymm ((h.surviving_le u v).trans_eq hz) (h.surviving_nn u v)
    rwa [hz, hz', zero_div, zero_div, zero_add]

theorem Tests.weighted_survival (h : b.Tests allowed e) (he : 0 ≤ e) (u v : Fin D) :
    rate v * b.surviving u v ≤ rate u * b.exposure u (some v) + e := by
  rcases lt_or_ge v u with hlt | hle
  · have hz := h.ascending u v hlt
    have hz' := le_antisymm ((h.surviving_le u v).trans_eq hz) (h.surviving_nn u v)
    rwa [hz, hz', mul_zero, mul_zero, zero_add]
  rw [rate_weight, rate_weight]
  apply (mul_le_mul_of_nonneg_left (h.survives he u v) (levels_pos v).le).trans
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (levels_anti hle)
      (div_nonneg (h.exposure_nn u _) (weight_pos u).le)) ?_
  have h₁ : levels (K := K) v ≤ (D : K) + 1 := (levels_le v).trans (by simp)
  apply (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ e / (D + 1 : K) by positivity)).trans
  rw [mul_div_cancel₀ _ (show (D + 1 : K) ≠ 0 by positivity)]

theorem Tests.demand (h : b.Tests allowed e) (u v t) :
    b.charged u v t ≤ rate u * b.exposure u v + 3 * e := by
  linarith [h.parts u v t, h.omitted_le u v t, h.overhang_le u v t,
    h.useful_index u v t, h.old_test u v t]

theorem Tests.replacement (h : b.Tests allowed e) (u v t) :
    b.charged u (some v) t ≤ (∑ x, b.freed u v x) + 2 * e := by
  linarith [h.parts u (some v) t, h.omitted_le u (some v) t,
    h.overhang_le u (some v) t, h.useful_freed u v t]

variable [Fintype T] [Nonempty T]

/-- Compute the actual maxima of all charges in the child. -/
def step (b : Sample K X T D) : Step K X D where
  portion u v := b.exposure u (some v)
  terminal u := b.exposure u none
  living := b.surviving
  peak u v := univ.sup' univ_nonempty (b.charged u (some v))
  terminalPeak u := univ.sup' univ_nonempty (b.charged u none)
  release := b.freed

theorem Tests.valid (h : b.Tests allowed e) (he : 0 ≤ e) :
    b.step.Valid allowed e where
  portion_nn u v := h.exposure_nn u (some v)
  terminal_nn u := h.exposure_nn u none
  monotone := h.ascending
  living_nn := h.surviving_nn
  survival := h.weighted_survival he
  peak_nn u v := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact (h.charge_nn u (some v) t).trans (le_sup' _ (mem_univ t))
  demand u v := sup'_le univ_nonempty _ (fun t _ => h.demand u (some v) t)
  terminal_demand u := sup'_le univ_nonempty _ (fun t _ => h.demand u none t)
  release_nn := h.freed_nn
  eligible := h.freed_support
  replaced u v := sup'_le univ_nonempty _ (fun t _ => h.replacement u v t)

def demand (b : Sample K X T D) (t : T) (u : Fin D) := ∑ v, b.charged u v t

omit [Fintype X] in
theorem demand_le (b : Sample K X T D) (t : T) (u : Fin D) :
    b.demand t u ≤ b.step.worst u := by
  rw [demand, Fintype.sum_option, add_comm]
  exact add_le_add (sum_le_sum fun v _ => le_sup' (b.charged u (some v)) (mem_univ t))
    (le_sup' (b.charged u none) (mem_univ t))

/-- The slot at which each charge is evaluated may vary among the steps. -/
def traceDemand : List (Sample K X T D × T) → Demands K D
  | [], _ => fun _ => 0
  | (b, t) :: _, 0 => b.demand t
  | _ :: tail, i+1 => traceDemand tail i

omit [Fintype X] in
theorem trace_fits (p : List (Sample K X T D × T)) :
    Fits (p.map fun bt => bt.1.step) (traceDemand p) := by
  induction p with
  | nil => exact trivial
  | cons bt tail ih =>
    obtain ⟨b,t⟩ := bt
    exact ⟨b.demand_le t, ih⟩

end Sample

end DSA.Reserve
