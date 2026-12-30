/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Loss
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace DSA.Hardness.Spacing
open Finset

/-!
## Counting failed interval tests

Cell t represents the unit address interval [t,t+1). The scan of a color
records its tested intervals and the occupied cells at the five snapshots.
At the last level only the snapshot before the red requests leave is needed.
The occupied cells may change arbitrarily between snapshots.
-/

/-- A family of test intervals with disjoint interiors in a strip of height
K + D, and the set of occupied cells of cardinality K at each snapshot. -/
structure Scan (K D J : ℕ) where
  tested : Finset ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  top : ∀ p ∈ tested, hi p ≤ K + D
  apart : ∀ p ∈ tested, ∀ q ∈ tested, p ≠ q → hi p ≤ lo q ∨ hi q ≤ lo p
  busy : Fin J → Finset ℕ
  inside : ∀ j, busy j ⊆ range (K + D)
  load : ∀ j, (busy j).card = K

variable {K D J a B u e R z ℓ L m : ℕ}

namespace Scan

variable (s : Scan K D J)

def free (p : ℕ) (j : Fin J) : Finset ℕ :=
  Ico (s.lo p) (s.hi p) \ s.busy j

def failed (a : ℕ) : Finset ℕ :=
  s.tested.filter (fun p => ∃ j, a ≤ (s.free p j).card)

/-- Each unoccupied cell can be charged only once at a given snapshot. -/
theorem free_bound (j : Fin J) :
    ∑ p ∈ s.tested, (s.free p j).card ≤ D := by
  have hd : (↑s.tested : Set ℕ).PairwiseDisjoint (fun p => s.free p j) := by
    intro p hp q hq hne
    refine disjoint_left.mpr ?_
    intro x hxp hxq
    have := mem_Ico.mp (mem_sdiff.mp hxp).1
    have := mem_Ico.mp (mem_sdiff.mp hxq).1
    rcases s.apart p hp q hq hne with h | h <;> omega
  have hs : s.tested.biUnion (fun p => s.free p j) ⊆ range (K + D) \ s.busy j := by
    refine biUnion_subset.mpr ?_
    intro p hp x hx
    obtain ⟨hl, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hl).2 (s.top p hp)), hn⟩
  rw [← card_biUnion hd]
  exact (card_le_card hs).trans_eq (by
    rw [card_sdiff_of_subset (s.inside j), card_range, s.load]; omega)

/-- Charge a failing interval to its free cells over all snapshots. In a
color phase J = 5, so this gives the two 5D bounds in the loss recurrence. -/
theorem failure_bound (a : ℕ) : (s.failed a).card * a ≤ J * D := by
  calc
    (s.failed a).card * a = ∑ _p ∈ s.failed a, a := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ p ∈ s.failed a, ∑ j, (s.free p j).card := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨j, hj⟩ := (mem_filter.mp hp).2
      exact hj.trans (single_le_sum (f := fun t => (s.free p t).card)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
    _ ≤ ∑ p ∈ s.tested, ∑ j, (s.free p j).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ J * D := by
      rw [sum_comm]
      exact (sum_le_sum (fun j _ => s.free_bound j)).trans_eq (by simp)

end Scan

/-- Count the gaps cut out by red parents. The tested gaps each contain
exactly B occupied cells. All but at most D have length exactly B. -/
theorem exact_rooms (s : Scan K D 1)
    (hB : ∀ p ∈ s.tested, (Ico (s.lo p) (s.hi p) ∩ s.busy 0).card = B) :
    s.tested.card ≤ (s.tested.filter (fun p => s.hi p - s.lo p = B)).card + D := by
  have hf := s.failure_bound 1
  have hs : s.tested.filter (fun p => ¬s.hi p - s.lo p = B) ⊆ s.failed 1 := by
    intro p hp
    obtain ⟨ht, hn⟩ := mem_filter.mp hp
    have hb := card_sdiff_add_card_inter (Ico (s.lo p) (s.hi p)) (s.busy 0)
    rw [hB p ht, Nat.card_Ico] at hb
    exact mem_filter.mpr ⟨ht, 0, by unfold Scan.free; omega⟩
  have he := card_filter_add_card_filter_not (s := s.tested) (fun p => s.hi p - s.lo p = B)
  have := card_le_card hs
  omega

/-- Apply the counting estimate directly to the red and blue scans at each
level and the last-level candidate gaps. The remaining list assumptions
are the trimming counts and the identification of candidate gaps. -/
theorem scanned_prefix (hz : z ≤ ℓ) (hℓ : ℓ ≤ L) (hL : 0 < L)
    {u e : ℕ → ℕ} (hstart : u z + 3 * e z = 0)
    (step : ∀ i, z ≤ i → i < ℓ → ∃ red blue : Scan K D 5,
      let a := 120 * L * 3 ^ (ℓ - i - 1)
      let fr := (red.failed a).card
      let fb := (blue.failed a).card
      u (i+1) ≤ 3 * (u i + 2 * e i + 3 * fr + fb) ∧
      e (i+1) ≤ e i + 2 * fr + 2 * fb)
    (s : Scan K D 1)
    (hB : ∀ p ∈ s.tested, (Ico (s.lo p) (s.hi p) ∩ s.busy 0).card = B)
    (hc : m ≤ s.tested.card + u ℓ + e ℓ)
    (hr : R = m - (s.tested.filter (fun p => s.hi p - s.lo p = B)).card) :
    R ≤ 2 * D := by
  apply prefix_loss hz hℓ hL hstart
  · intro i hi hi'
    obtain ⟨red, blue, hu, he⟩ := step i hi hi'
    exact ⟨_, _, hu, he, red.failure_bound _, blue.failure_bound _⟩
  · have := exact_rooms s hB
    omega


/-- The arithmetic part of the four events. The load at each event consists
of an integral number of units. If fewer than one unit is free throughout,
the number of arrivals of each size is forced. -/
theorem division_counts {σ n₁₀ n₁₁ n₇ n₃ n₇' n₄ n₇'' : ℕ} (hσ : σ < a)
    (snap : ∀ t ∈ [10*n₁₀ + 11*n₁₁, 11*n₁₁ + 7*n₇ + 3*n₃,
        7*n₇ + 3*n₃ + 7*n₇' + 4*n₄, 7*n₇ + 7*n₇' + 7*n₇''],
      t*a ≤ 21*a+σ ∧ 21*a+σ < t*a+a) :
    n₁₀ = 1 ∧ n₁₁ = 1 ∧ n₇ = 1 ∧ n₃ = 1 ∧ n₇' = 1 ∧ n₄ = 1 ∧ n₇'' = 1 := by
  have force (t : ℕ) (ht : t*a ≤ 21*a+σ ∧ 21*a+σ < t*a+a) : t = 21 := by
    have hu := Nat.lt_of_mul_lt_mul_right (show t*a < 22*a by omega)
    have hl := Nat.lt_of_mul_lt_mul_right (show 21*a < (t+1)*a by rw [add_mul]; omega)
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at snap
  have h₁ := force _ (snap _ (.inl rfl))
  have h₂ := force _ (snap _ (.inr (.inl rfl)))
  have h₃ := force _ (snap _ (.inr (.inr (.inl rfl))))
  have h₄ := force _ (snap _ (.inr (.inr (.inr rfl))))
  omega

/-- Two requests of sizes h and k at addresses x and y are disjoint. -/
def Separate (x h y k : ℕ) : Prop := x + h ≤ y ∨ y + k ≤ x

/-- Rigidity of a successful division. The two persistent children begin
at r and s. The last arrival b must be between them, in the orientation
fixed by the initial 10 and 11. Only the indicated coexistence constraints
are needed. The temporary request of height 4 can even be ignored. -/
theorem division_order {σ x y r t s b : ℕ} (hσ : σ < a)
    (hx : x + 10*a ≤ 21*a+σ) (hy : y + 11*a ≤ 21*a+σ)
    (hr : r + 7*a ≤ 21*a+σ) (ht : t + 3*a ≤ 21*a+σ)
    (hs : s + 7*a ≤ 21*a+σ) (hb : b + 7*a ≤ 21*a+σ)
    (hxy : Separate x (10*a) y (11*a))
    (hry : Separate r (7*a) y (11*a)) (hty : Separate t (3*a) y (11*a))
    (hrt : Separate r (7*a) t (3*a))
    (hrs : Separate r (7*a) s (7*a)) (hts : Separate t (3*a) s (7*a))
    (hrb : Separate r (7*a) b (7*a)) (hsb : Separate s (7*a) b (7*a)) :
    (x + 10*a ≤ y ∧ r + 7*a ≤ b ∧ b + 7*a ≤ s) ∨
    (y + 11*a ≤ x ∧ s + 7*a ≤ b ∧ b + 7*a ≤ r) := by
  unfold Separate at *
  rcases hxy with h | h
  · have h₁ : r + 7*a ≤ y := by omega
    have h₂ : t + 3*a ≤ y := by omega
    have h₃ : 10*a ≤ s := by omega
    left
    omega
  · have h₁ : y + 11*a ≤ r := by omega
    have h₂ : y + 11*a ≤ t := by omega
    have h₃ : s + 7*a ≤ 11*a + σ := by omega
    right
    omega

end DSA.Hardness.Spacing
