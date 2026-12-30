/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Reserve

/-!
# Consistent reserve assignments down the time tree

Each slot gives a path of steps. A node is identified by its path from
the root, common to all its slots. The assignment at the node depends on
this prefix alone. Its charges are evaluated along a full path using the
actual demands at the chosen slot. All estimates are pointwise in the slot.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ} [Fintype X]

/-- Initial available widths. `first` is the index of the first threshold. -/
def initial (first : Fin D) (u : Fin D) : K := if u = first then 1 else 0

/-- At the root all inventory is in overflow. -/
def seed (first : Fin D) (e : K) : Inventory K X D
  | u, none => rate u * initial first u + slack D e
  | _, some _ => 0

variable {allowed : Fin D → X → Prop} {e : K} {A : Fin D → K}
  {H : Inventory K X D} {s : Step K X D} {path : List (Step K X D)}

theorem start (first : Fin D) (he : 0 ≤ e) :
    Ready allowed e (initial first) (seed first e) where
  nonneg u x := by
    cases x with
    | none =>
      refine add_nonneg (mul_nonneg (rate_pos u).le ?_) ?_
      · unfold initial
        split <;> simp
      · unfold slack; positivity
    | some x => exact le_rfl
  support _ _ _ := rfl
  enough u := by simp [mass, Fintype.sum_option, seed]
  width_nn u := by unfold initial; split <;> simp

/-- Local estimates hold on each edge. Successive thresholds have exactly
the widths inherited from the preceding step. -/
inductive Chain (allowed : Fin D → X → Prop) (e : K) :
    (Fin D → K) → List (Step K X D) → Prop
  | nil (A : Fin D → K) : Chain allowed e A []
  | cons {s : Step K X D} {tail : List (Step K X D)} :
      s.Valid allowed e → Chain allowed e s.target tail →
        Chain allowed e s.source (s :: tail)

/-- Active height at each depth and each source threshold. -/
abbrev Demands (K : Type*) (D : ℕ) := ℕ → Fin D → K

/-- At every step the current charge is bounded by the sum of the
label-pair maxima of that child. -/
def Fits : List (Step K X D) → Demands K D → Prop
  | [], _ => True
  | s :: tail, d => (∀ u, d 0 u ≤ s.worst u) ∧ Fits tail (fun i => d (i+1))

/-- The inventory on arrival at a node is a fold over the proper ancestors. -/
def enter (e : K) (H : Inventory K X D) (path : List (Step K X D)) :=
  path.foldl (advance e) H

/-- The total charge at the chosen slot in a single destination. -/
def cost (e : K) (x : Option X) : Inventory K X D → List (Step K X D) →
    Demands K D → K
  | _, [], _ => 0
  | H, s :: tail, d => charge H (d 0) x +
      cost e x (advance e H s) tail (fun i => d (i+1))

/-- The total mass released into the destination, counting the new overflow
budget at each level when `x = none`. -/
def supplied (e : K) (x : Option X) : List (Step K X D) → K
  | [] => 0
  | s :: tail => (∑ v, s.fresh e v x) + supplied e x tail

omit [IsStrictOrderedRing K] in
/-- Splitting at any node isolates the charge made with its own inventory.
No demand along the suffix can influence that inventory. -/
theorem cost_append (e : K) (x : Option X) (H : Inventory K X D)
    (a b : List (Step K X D)) (d : Demands K D) :
    cost e x H (a ++ b) d =
      cost e x H a d + cost e x (enter e H a) b (fun i => d (i + a.length)) := by
  induction a generalizing H d with
  | nil => simp [cost, enter]
  | cons s a ih =>
    rw [List.cons_append, cost, cost, ih, ← add_assoc]
    simp [enter, Nat.add_assoc]

/-- Monotonicity expresses the cell size rule. An earlier cell eligible for
a source threshold remains eligible at a later threshold. -/
def Nested (allowed : Fin D → X → Prop) : Prop :=
  ∀ ⦃u v⦄, u ≤ v → ∀ x, allowed u x → allowed v x

/-- The assignment at any node consists of D probability vectors with
the required cell support. -/
theorem Chain.distributions (hc : Chain allowed e A path)
    (hr : Ready allowed e A H) (he : 0 < e) (hm : Nested allowed) (u : Fin D) :
    (∀ x, 0 ≤ share (enter e H path) u x) ∧
    (∑ x, share (enter e H path) u x) = 1 ∧
    (∀ x, ¬ allowed u x → share (enter e H path) u (some x) = 0) := by
  induction hc generalizing H with
  | nil => exact ⟨hr.share_nn he u, hr.share_sum he u, hr.share_support u⟩
  | cons hs _ ih => exact ih (hr.after_step he hm hs)

/-- Pointwise capacity along an arbitrary finite root-to-slot path. -/
theorem Chain.bound (hc : Chain allowed e A path)
    (hr : Ready allowed e A H) (he : 0 < e) (hm : Nested allowed)
    (x : Option X) {d : Demands K D} (hd : Fits path d) :
    cost e x H path d ≤ (∑ u, H u x) + supplied e x path := by
  induction hc generalizing H d with
  | nil =>
    rw [cost, supplied, add_zero]
    exact sum_nonneg fun u _ => hr.nonneg u x
  | @cons s tail hs _ ih =>
    rw [Fits] at hd
    rw [cost, supplied]
    have hnext := ih (hr.after_step he hm hs) hd.2
    have hnow := hr.conservation he hs (d 0) hd.1 x
    linarith

/-- In a real cell the total charge is at most the sum of the widths of its
released useful parts. There is no initial budget in a real cell. -/
theorem Chain.cell_bound {first : Fin D} (hc : Chain allowed e (initial first) path)
    (he : 0 < e) (hm : Nested allowed) (x : X) {d : Demands K D} (hd : Fits path d) :
    cost e (some x) (seed first e) path d ≤ supplied e (some x) path := by
  simpa only [seed, sum_const_zero, zero_add] using
    hc.bound (start first he.le) he hm (some x) hd

omit [IsStrictOrderedRing K] [LinearOrder K] [Fintype X] in
theorem seed_total (first : Fin D) (hf : first.val = 0) (e : K) :
    (∑ u, seed (X := X) first e u none) =
      2 / ((D : K) + 1) + D * slack D e := by
  simp [seed, initial, sum_add_distrib, mul_ite, rate, hf]

omit [IsStrictOrderedRing K] [LinearOrder K] [Fintype X] in
theorem supplied_total (e : K) (path : List (Step K X D)) :
    supplied e none path =
      (path.length : K) * (D * (slack D e + D * (3 * e))) := by
  induction path with
  | nil => simp [supplied]
  | cons s tail ih =>
    simp [supplied, Step.fresh, ih]
    ring

private theorem scale_error {c k S : K} (hS : 0 < S) (hc : c ≤ k * S ^ 3) :
    c * (1/S) ^ 4 ≤ k * (1/S) := by
  rw [one_div, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (pow_pos hS _) hS]
  apply (mul_le_mul_of_nonneg_right hc hS.le).trans
  exact le_of_eq (by ring)

/-- Both error budgets fit for every S ≥ D+2. -/
theorem error_budgets (D : ℕ) {S : K} (hS : (D : K) + 2 ≤ S) :
    let a := 1/S
    let e := a ^ 4
    (D : K) * slack D e ≤ a ∧
    (D : K) * (slack D e + D * (3 * e)) ≤ 2 * a := by
  have h₀ : (0 : K) < D + 2 := by positivity
  have h₁ := h₀.trans_le hS
  have h₃ := pow_le_pow_left₀ h₀.le hS 3
  have d0 := Nat.cast_nonneg (α := K) D
  have d2 := sq_nonneg (D : K)
  have d3 := pow_nonneg d0 3
  dsimp only [slack]
  constructor
  · have hb : (D : K) * (4 * (D + 1 : K)) ≤ 1 * S ^ 3 := by linarith
    simpa only [one_mul, mul_assoc] using scale_error h₁ hb
  · have hb : (D : K) * (4 * (D + 1 : K) + D * 3) ≤ 2 * S ^ 3 := by linarith
    rw [← mul_assoc (D : K) 3, ← add_mul, ← mul_assoc]
    exact scale_error h₁ hb

/-- Cost of gap transfers, overflow term. No parameter depends on the number
of slots or on the number of nodes at a depth. -/
theorem Chain.overflow_bound {first : Fin D} (hf : first.val = 0)
    {S : K} (hS : (D : K) + 2 ≤ S) {p : ℕ} (hp : 1 ≤ p) (hlen : path.length ≤ p)
    (hc : Chain allowed ((1/S) ^ 4) (initial first) path)
    (hm : Nested allowed) {d : Demands K D} (hd : Fits path d) :
    cost ((1/S) ^ 4) none (seed first ((1/S) ^ 4)) path d ≤
      2 / ((D : K) + 1) + 3 * (p : K) * (1/S) := by
  have h₁ : 0 < S := lt_of_lt_of_le (by positivity) hS
  have he : 0 < (1/S) ^ 4 := by positivity
  have h := hc.bound (start first he.le) he hm none hd
  rw [seed_total first hf, supplied_total] at h
  obtain ⟨hb₁, hb₂⟩ := error_budgets D hS
  have hlen' : (path.length : K) ≤ p := Nat.cast_le.mpr hlen
  have hp' : (1 : K) ≤ p := by exact_mod_cast hp
  have ha : 0 ≤ 1/S := by positivity
  have hcost := (mul_le_mul_of_nonneg_left hb₂ (Nat.cast_nonneg (α := K) path.length)).trans
    (mul_le_mul_of_nonneg_right hlen' (by positivity))
  linarith [mul_le_mul_of_nonneg_right hp' ha]

end DSA.Reserve
