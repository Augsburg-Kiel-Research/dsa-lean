/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Reuse of the reserve for gap transfers

One step describes a parent and one of its children. The labels in `Fin D`
represent thresholds two through D+1. The terminal label D+2 is accounted
for separately since it produces no surviving points. The cell set X is
finite. A reserve is measured by its *mass in each cell*, with `none`
denoting overflow. Splitting a row in fixed proportions therefore never
uses different fractions for different parts of a lifetime.

We may retain surplus mass. This lets us keep every released piece at
density one and budget two error units per pair, instead of trimming each
release and paying only the actual shortfall. Normalizing at the next
step makes surplus harmless.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

/-- The factor tᵤ/W(u), after cancellation of the positive factor ℓ(u). -/
def rate (u : Fin D) : K := 2 / (((D - u.val : ℕ) : K) + 1)

theorem rate_pos (u : Fin D) : (0 : K) < rate u := by
  unfold rate
  positivity

/-- Rounding allowance per source threshold. -/
def slack (D : ℕ) (e : K) := 4 * (D + 1 : K) * e

/-- One step down a path. All maxima are local to the child. -/
structure Step (K X : Type*) (D : ℕ) where
  portion : Fin D → Fin D → K
  terminal : Fin D → K
  living : Fin D → Fin D → K
  peak : Fin D → Fin D → K
  terminalPeak : Fin D → K
  release : Fin D → Fin D → X → K

namespace Step

variable (s : Step K X D)

/-- Width of the old available set. -/
def source (u : Fin D) := (∑ v, s.portion u v) + s.terminal u

/-- Width of the new available set. -/
def target (v : Fin D) := ∑ u, s.living u v

/-- Weighted threshold mass, constant in the child. -/
def quota (u v : Fin D) := rate u * s.portion u v

/-- Retain from the parent exactly the mass not promised to this label pair. -/
def carry (u v : Fin D) := max (s.quota u v - s.peak u v) 0

/-- Total charge if all label pairs attained their maxima simultaneously. -/
def worst (u : Fin D) := (∑ v, s.peak u v) + s.terminalPeak u

/-- The fresh mass put in each destination for the child.
At overflow this pays the new slack, D errors from the survival tests
and 2D errors from the release estimates. -/
def fresh (e : K) (v : Fin D) : Option X → K
  | none => slack D e + (D : K) * (3 * e)
  | some x => ∑ u, s.release u v x

variable [Fintype X]

/-- Local hypotheses supplied by the grid and gap estimates. The predicate
`allowed` records which cells are usable at a threshold. -/
structure Valid (allowed : Fin D → X → Prop) (e : K) : Prop where
  portion_nn : ∀ u v, 0 ≤ s.portion u v
  terminal_nn : ∀ u, 0 ≤ s.terminal u
  monotone : ∀ u v, v < u → s.portion u v = 0
  living_nn : ∀ u v, 0 ≤ s.living u v
  survival : ∀ u v, rate v * s.living u v ≤ s.quota u v + e
  peak_nn : ∀ u v, 0 ≤ s.peak u v
  demand : ∀ u v, s.peak u v ≤ s.quota u v + 3 * e
  terminal_demand : ∀ u, s.terminalPeak u ≤ rate u * s.terminal u + 3 * e
  release_nn : ∀ u v x, 0 ≤ s.release u v x
  eligible : ∀ u v x, ¬ allowed v x → s.release u v x = 0
  replaced : ∀ u v, s.peak u v ≤ (∑ x, s.release u v x) + 2 * e

variable {s} {allowed : Fin D → X → Prop} {e : K}

theorem Valid.source_nn (h : s.Valid allowed e) (u : Fin D) :
    0 ≤ s.source u :=
  add_nonneg (sum_nonneg fun v _ => h.portion_nn u v) (h.terminal_nn u)

theorem Valid.carry_zero (h : s.Valid allowed e) {u v : Fin D} (hlt : v < u) :
    s.carry u v = 0 := by
  unfold carry quota
  rw [h.monotone u v hlt, mul_zero, max_eq_right (sub_nonpos.mpr (h.peak_nn u v))]

theorem Valid.fresh_nn (h : s.Valid allowed e) (he : 0 ≤ e)
    (v : Fin D) (x : Option X) : 0 ≤ s.fresh e v x := by
  cases x with
  | none => simp only [fresh, slack]; positivity
  | some x => exact sum_nonneg fun u _ => h.release_nn u v x

/-- Debit the pairwise maxima before splitting the remainder.
This uses constancy of each weighted quota in the child. -/
theorem Valid.debit (h : s.Valid allowed e) (he : 0 ≤ e) (u : Fin D) :
    s.worst u + ∑ v, s.carry u v ≤ rate u * s.source u + slack D e := by
  have pair (v : Fin D) : s.peak u v + s.carry u v ≤ s.quota u v + 3 * e := by
    unfold carry
    rcases le_total (s.quota u v - s.peak u v) 0 with hle | hge
    · rw [max_eq_right hle, add_zero]
      exact h.demand u v
    · rw [max_eq_left hge]
      linarith
  have total := sum_le_sum (s := univ) (fun v _ => pair v)
  simp only [sum_add_distrib, quota, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at total
  unfold worst source slack
  rw [mul_add]
  linarith [h.terminal_demand u, mul_nonneg (Nat.cast_nonneg (α := K) D) he]

/-- The new releases plus the part carried forward cover the next threshold
mass even under the full allowed error in the survival tests. -/
theorem Valid.replenish (h : s.Valid allowed e) (v : Fin D) :
    rate v * s.target v + slack D e ≤
      (∑ u, s.carry u v) + ∑ x, s.fresh e v x := by
  have pair (u : Fin D) : rate v * s.living u v ≤
      s.carry u v + (∑ x, s.release u v x) + 3 * e := by
    have hc : s.quota u v - s.peak u v ≤ s.carry u v := le_max_left _ _
    linarith [h.survival u v, h.replaced u v]
  have total := sum_le_sum (s := univ) (fun u _ => pair u)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at total
  rw [Fintype.sum_option]
  simp only [fresh, target]
  rw [sum_comm (f := fun x u => s.release u v x)]
  linarith

end Step

/-- Row u holds mass usable by all the requests charged to threshold u. -/
abbrev Inventory (K X : Type*) (D : ℕ) := Fin D → Option X → K

variable [Fintype X]

def mass (H : Inventory K X D) (u : Fin D) := ∑ x, H u x

/-- The common vector used by a whole group. Its definition involves only the
inventory on arrival at the parent, with no child data. -/
def share (H : Inventory K X D) (u : Fin D) (x : Option X) := H u x / mass H u

/-- The invariant allows surplus. Capacity is proved separately by adding up
the actual charges and the new inventories along a path. -/
structure Ready (allowed : Fin D → X → Prop) (e : K) (A : Fin D → K)
    (H : Inventory K X D) : Prop where
  nonneg : ∀ u x, 0 ≤ H u x
  support : ∀ u x, ¬ allowed u x → H u (some x) = 0
  enough : ∀ u, rate u * A u + slack D e ≤ mass H u
  width_nn : ∀ u, 0 ≤ A u

variable {allowed : Fin D → X → Prop} {e : K} {A : Fin D → K}
  {H : Inventory K X D} {s : Step K X D}

theorem Ready.mass_pos (h : Ready allowed e A H) (he : 0 < e) (u : Fin D) :
    0 < mass H u := by
  apply lt_of_lt_of_le _ (h.enough u)
  refine add_pos_of_nonneg_of_pos (mul_nonneg (rate_pos u).le (h.width_nn u)) ?_
  unfold slack
  positivity

theorem Ready.share_nn (h : Ready allowed e A H) (he : 0 < e)
    (u : Fin D) (x : Option X) : 0 ≤ share H u x :=
  div_nonneg (h.nonneg u x) (h.mass_pos he u).le

theorem Ready.share_sum (h : Ready allowed e A H) (he : 0 < e) (u : Fin D) :
    ∑ x, share H u x = 1 := by
  simp only [share, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (h.mass_pos he u).ne'

omit [IsStrictOrderedRing K] in
theorem Ready.share_support (h : Ready allowed e A H) (u : Fin D) (x : X)
    (hx : ¬ allowed u x) : share H u (some x) = 0 := by
  rw [share, h.support u x hx, zero_div]

/-- Split the retained mass and deposit the new releases. -/
def advance (e : K) (H : Inventory K X D) (s : Step K X D) : Inventory K X D :=
  fun v x => (∑ u, s.carry u v * share H u x) + s.fresh e v x

/-- Advancing the inventory does not require the active demands at any slot. -/
theorem Ready.after_step (h : Ready allowed e A H) (he : 0 < e)
    (mono : ∀ ⦃u v⦄, u ≤ v → ∀ x, allowed u x → allowed v x)
    (hs : s.Valid allowed e) : Ready allowed e s.target (advance e H s) where
  nonneg v x := add_nonneg
    (sum_nonneg fun u _ => mul_nonneg (le_max_right _ _) (h.share_nn he u x))
    (hs.fresh_nn he.le v x)
  support v x hx := by
    unfold DSA.Reserve.advance
    rw [sum_eq_zero, zero_add]
    · exact sum_eq_zero fun u _ => hs.eligible u v x hx
    · intro u _
      rcases lt_or_ge v u with hlt | hle
      · rw [hs.carry_zero hlt, zero_mul]
      · rw [h.share_support u x (fun hu => hx (mono hle x hu)), mul_zero]
  enough v := by
    unfold mass DSA.Reserve.advance
    rw [sum_add_distrib, sum_comm]
    simp_rw [← mul_sum, h.share_sum he, mul_one]
    exact hs.replenish v
  width_nn v := sum_nonneg fun u _ => hs.living_nn u v

/-- Full amount assigned to one destination from the requests active at
the chosen slot, grouped by source threshold. -/
def charge (H : Inventory K X D) (d : Fin D → K) (x : Option X) :=
  ∑ u, d u * share H u x

/-- The actual charges and retained mass never reuse the same capacity. -/
theorem Ready.conservation (h : Ready allowed e s.source H) (he : 0 < e)
    (hs : s.Valid allowed e) (d : Fin D → K) (hd : ∀ u, d u ≤ s.worst u)
    (x : Option X) :
    charge H d x + (∑ v, advance e H s v x) ≤
      (∑ u, H u x) + ∑ v, s.fresh e v x := by
  have one (u : Fin D) :
      d u * share H u x + (∑ v, s.carry u v * share H u x) ≤ H u x := by
    rw [← sum_mul, ← add_mul]
    have bound := (add_le_add (hd u) (le_refl (∑ v, s.carry u v))).trans
      ((hs.debit he.le u).trans (h.enough u))
    apply (mul_le_mul_of_nonneg_right bound (h.share_nn he u x)).trans
    rw [share, mul_div_cancel₀ _ (h.mass_pos he u).ne']
  unfold charge DSA.Reserve.advance
  rw [sum_add_distrib, ← add_assoc, sum_comm (f := fun v u => s.carry u v * share H u x),
    ← sum_add_distrib]
  exact add_le_add (sum_le_sum fun u _ => one u) le_rfl

end DSA.Reserve
