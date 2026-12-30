/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountLocal

@[expose] public section

/-!
# Counting exceptional iterations in the long divisions

The counts concern a single phase, hence a single color, until the
final summation. All estimates are multiplied by the unit `a` to avoid
rounding any of the loss terms.
-/

namespace DSA.Hardness.Arity
open Finset

variable {α : Type} {a D n : ℕ}

/-- A failed test uses at least one unit of the total resource. -/
theorem filter_loss (s : Finset α) (test : α → Prop) [DecidablePred test]
    (cost : α → ℕ) (bound : ∑ p ∈ s, cost p ≤ D)
    (miss : ∀ p ∈ s, ¬ test p → a ≤ cost p) :
    s.card*a ≤ (s.filter test).card*a + D := by
  calc
    _ = ∑ _ ∈ s, a := by simp
    _ ≤ ∑ p ∈ s, ((if test p then a else 0) + cost p) := by
      refine sum_le_sum fun p hp => ?_
      split
      · exact Nat.le_add_right _ _
      · next h => simpa using miss p hp h
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left bound _

/-- A common set of snapshots tests all parents simultaneously. -/
theorem snapshot_loss {k : ℕ} (s : Finset α) (cost : Fin k → α → ℕ)
    (bound : ∀ j, ∑ p ∈ s, cost j p ≤ D) :
    s.card*a ≤ (s.filter fun p => ∀ j, cost j p < a).card*a + k*D := by
  refine filter_loss s _ (fun p => ∑ j, cost j p) ?_ ?_
  · rw [sum_comm]
    exact (sum_le_sum (fun j _ => bound j)).trans_eq (by simp)
  · intro p _ h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact hj.trans (single_le_sum (f := fun i => cost i p) (by intros; omega) (mem_univ j))

/-- If every interval receives a job, each interval receiving extras
accounts for at least one job in excess of the interval count. -/
theorem single_count (s : Finset α) (v : α → ℕ)
    (pos : ∀ p ∈ s, 0 < v p) (tot : ∑ p ∈ s, v p ≤ n) :
    2*s.card ≤ n + (s.filter fun p => v p = 1).card := by
  calc
    _ = ∑ _ ∈ s, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ s, (v p + if v p = 1 then 1 else 0) := by
      refine sum_le_sum fun p hp => ?_
      have := pos p hp
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      exact Nat.add_le_add_right tot _

/-- Simultaneous uniqueness for two kinds of jobs. -/
theorem pair_count (s : Finset α) (v w : α → ℕ)
    (pos : ∀ p ∈ s, 0 < v p ∧ 0 < w p)
    (tv : ∑ p ∈ s, v p ≤ n) (tw : ∑ p ∈ s, w p ≤ n) :
    3*s.card ≤ 2*n + (s.filter fun p => v p = 1 ∧ w p = 1).card := by
  calc
    _ = ∑ _ ∈ s, (3 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ s, (v p + w p + if v p = 1 ∧ w p = 1 then 1 else 0) := by
      refine sum_le_sum fun p hp => ?_
      have := pos p hp
      split <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      omega

/-- The budget in addresses, equal to `a*Q` in the manuscript. -/
def budget (Φ D a : ℕ) := Φ*a + 7*D

structure Census (α : Type) (r : ℕ) where
  n : ℕ
  tested : Finset α
  firstHoles : α → ℕ
  terminals : α → ℕ
  holes : Stage r → Fin 6 → α → ℕ
  heads : Stage r → α → ℕ
  merged : Stage r → α → ℕ

namespace Census

variable {r Φ : ℕ} (P : Census α r)

def initial (a : ℕ) := P.tested.filter (fun p => P.firstHoles p < a)
def controlled (a : ℕ) := (P.initial a).filter (fun p => P.terminals p = 1)
def passing (a : ℕ) (j : Stage r) :=
  (P.controlled a).filter (fun p => ∀ k, P.holes j k p < a)
def good (a : ℕ) (j : Stage r) :=
  (P.passing a j).filter (fun p => P.heads j p = 1 ∧ P.merged j p = 1)

def exceptions [DecidableEq α] (a : ℕ) (j : Stage r) :=
  P.controlled a \ P.good a j

/-- Observations needed from the packing. Counts are only needed on
the disjoint tested intervals, and can be strictly less than `n`. -/
structure Valid (Φ D a : ℕ) : Prop where
  missed : P.n*a ≤ P.tested.card*a + Φ*a + 6*D
  first_space : ∑ p ∈ P.tested, P.firstHoles p ≤ D
  terminal_mass : ∀ p ∈ P.initial a, ∃ H W, 22*H + 41*P.terminals p + 42*W = 21*r
  terminal_count : ∑ p ∈ P.initial a, P.terminals p ≤ P.n
  space : ∀ j k, ∑ p ∈ P.controlled a, P.holes j k p ≤ D
  masses : ∀ j, ∀ p ∈ P.passing a j, MergeMass r (P.heads j p) (P.merged j p)
  head_count : ∀ j, ∑ p ∈ P.passing a j, P.heads j p ≤ P.n
  merge_count : ∀ j, ∑ p ∈ P.passing a j, P.merged j p ≤ P.n

theorem initial_bound (v : P.Valid Φ D a) :
    P.n*a ≤ (P.initial a).card*a + budget Φ D a := by
  have ht := filter_loss P.tested (fun p => P.firstHoles p < a) P.firstHoles
    v.first_space (fun _ _ h => le_of_not_gt h)
  have := v.missed
  unfold initial budget
  omega

theorem controlled_bound (hr : r%2 = 1) (v : P.Valid Φ D a) :
    P.n*a ≤ (P.controlled a).card*a + 2*budget Φ D a := by
  have ht := P.initial_bound v
  have hc := Nat.mul_le_mul_right a (single_count (P.initial a) P.terminals (by
    intro p hp
    obtain ⟨H,W,h⟩ := v.terminal_mass p hp
    have := terminal_odd hr h
    omega) v.terminal_count)
  rw [Nat.mul_assoc, Nat.add_mul] at hc
  unfold controlled
  omega

theorem pass_loss (v : P.Valid Φ D a) (j : Stage r) :
    (P.controlled a).card*a ≤ (P.passing a j).card*a + 6*D :=
  snapshot_loss _ _ (v.space j)

theorem passing_bound (hr : r%2 = 1) (v : P.Valid Φ D a) (j : Stage r) :
    P.n*a ≤ (P.passing a j).card*a + 2*budget Φ D a + 6*D := by
  have := P.controlled_bound hr v
  have := P.pass_loss v j
  omega

theorem good_subset (a : ℕ) (j : Stage r) : P.good a j ⊆ P.controlled a :=
  (filter_subset _ _).trans (filter_subset _ _)

variable [DecidableEq α]

theorem exception_bound (hr : r%2 = 1) (v : P.Valid Φ D a) (j : Stage r) :
    (P.exceptions a j).card*a ≤ 4*budget Φ D a + 18*D := by
  have hc := P.controlled_bound hr v
  have ht := P.pass_loss v j
  have hu := Nat.mul_le_mul_right a (pair_count (P.passing a j) (P.heads j) (P.merged j)
    (fun p hp => (v.masses j p hp).pos) (v.head_count j) (v.merge_count j))
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 2] at hu
  rw [exceptions,card_sdiff_of_subset (P.good_subset a j),Nat.sub_mul,good]
  omega

def failures (a : ℕ) (p : α) := univ.filter (fun j => p ∈ P.exceptions a j)

theorem exception_swap (a : ℕ) :
    ∑ p ∈ P.controlled a, (P.failures a p).card = ∑ j, (P.exceptions a j).card := by
  simp only [failures, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
  have sub : P.exceptions a j ⊆ P.controlled a := sdiff_subset
  rw [filter_mem_eq_inter, inter_eq_right.mpr sub]

end Census

variable [DecidableEq α] {r Φ : ℕ}

def totalExceptions (P : Bool → Census α r) (a : ℕ) :=
  ∑ c, ∑ j, ((P c).exceptions a j).card

/-- Pair counts can equivalently be summed by parent, with multiplicity. -/
theorem total_by_parent (P : Bool → Census α r) (a : ℕ) :
    totalExceptions P a = ∑ c, ∑ p ∈ (P c).controlled a, ((P c).failures a p).card :=
  sum_congr rfl fun c _ => ((P c).exception_swap a).symm

/-- Keep the coefficient for unused space before the final relaxation. -/
theorem exception_sum (hr : 7 ≤ r ∧ r%2 = 1) (P : Bool → Census α r)
    (v : ∀ c, (P c).Valid Φ D a) :
    totalExceptions P a * a ≤ (r-1)*(4*budget Φ D a + 18*D) := by
  unfold totalExceptions
  simp only [sum_mul]
  have hw : 2*(iters r+1) = r-1 := by have := width hr; omega
  calc
    _ ≤ ∑ _ : Bool, ∑ _ : Stage r, (4*budget Φ D a + 18*D) :=
      sum_le_sum fun c _ => sum_le_sum fun j _ => (P c).exception_bound hr.2 (v c) j
    _ = _ := by
      rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_univ, card_univ,
        Fintype.card_bool, Fintype.card_fin, ← Nat.mul_assoc, hw]

/-- In fact `Q ≥ 7 D/a` gives coefficient seven, hence also the
coefficient twenty-two used in the loss recurrence. -/
theorem exception_total (hr : 7 ≤ r ∧ r%2 = 1) (P : Bool → Census α r)
    (v : ∀ c, (P c).Valid Φ D a) :
    totalExceptions P a * a ≤ 7*r*budget Φ D a := by
  apply (exception_sum hr P v).trans
  rw [Nat.mul_comm 7 r, Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (by unfold budget; omega)

theorem exception_total_le (hr : 7 ≤ r ∧ r%2 = 1) (P : Bool → Census α r)
    (v : ∀ c, (P c).Valid Φ D a) :
    totalExceptions P a * a ≤ 22*r*budget Φ D a :=
  (exception_total hr P v).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end DSA.Hardness.Arity
