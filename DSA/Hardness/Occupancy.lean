/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Prefix
public import DSA.Hardness.Spacing

@[expose] public section

/-!
# Occupied cells at prefix snapshots

The count is taken directly from the integral placement of the timed
requests. Each occupied cell belongs to exactly one live request.
Restricting a placement after an extension keeps the addresses of all
old jobs, including those whose departure was delayed.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J : Type} {P : Prefix J} {y : J → ℕ} {H K D L t a : ℕ}

def Packed (P : Prefix J) (y : J → ℕ) (H : ℕ) : Prop :=
  P.input.Fits (fun j => (y j : ℝ)) (H : ℝ)

theorem Packed.top_nat (hp : P.Packed y H) (j : J) : y j + P.height j ≤ H := by
  have top := hp.top j
  rw [P.integral j, Rat.cast_natCast] at top
  exact_mod_cast top

theorem Packed.apart (hp : P.Packed y H) {i j : J} (hi : P.Active i t)
    (hj : P.Active j t) (hne : i ≠ j) :
    y i + P.height i ≤ y j ∨ y j + P.height j ≤ y i := by
  have meet := P.input.meet_of_active ((P.active_iff i t).mpr hi) ((P.active_iff j t).mpr hj)
  have sep := hp.sep i j hne meet
  rw [P.integral i, P.integral j, Rat.cast_natCast, Rat.cast_natCast] at sep
  exact_mod_cast sep

/-- All old lifetimes are contained in the extended lifetimes. -/
theorem Packed.restrict {ha : 0 < a} {z : P.Next → ℕ}
    (hp : (P.extend ha).Packed z H) : P.Packed (fun j => z (.inl j)) H := by
  refine ⟨hp.nonneg, fun i => hp.bottom (.inl i), fun i => hp.top (.inl i), ?_⟩
  intro i j hne meet
  have meet' : (P.extend ha).input.Meet (.inl i) (.inl j) := by
    change (P.start i : ℚ) < P.nextStop j ∧ (P.start j : ℚ) < P.nextStop i
    exact ⟨meet.1.trans_le (Nat.cast_le.mpr (P.old_times j).1),
      meet.2.trans_le (Nat.cast_le.mpr (P.old_times i).1)⟩
  exact hp.sep (.inl i) (.inl j) (fun h => hne (Sum.inl.inj h)) meet'

variable [Fintype J]

def occupied (P : Prefix J) (y : J → ℕ) (t : ℕ) : Finset ℕ :=
  (P.input.live t).biUnion fun j => Ico (y j) (y j + P.height j)

theorem mem_occupied {c : ℕ} :
    c ∈ P.occupied y t ↔ ∃ j, P.Active j t ∧ y j ≤ c ∧ c < y j + P.height j := by
  simp only [occupied, mem_biUnion, Instance.mem_live, active_iff, mem_Ico]

theorem Packed.occupied_subset (hp : P.Packed y H) (t : ℕ) :
    P.occupied y t ⊆ range H := by
  intro c hc
  obtain ⟨j,_,_,htop⟩ := mem_occupied.mp hc
  exact mem_range.mpr (htop.trans_le (hp.top_nat j))

theorem Packed.occupied_load (hp : P.Packed y H) (t : ℕ) :
    ((P.occupied y t).card : ℚ) = P.input.load t := by
  have hd : (↑(P.input.live t) : Set J).PairwiseDisjoint
      (fun j => Ico (y j) (y j + P.height j)) := by
    intro i hi j hj hne
    have ai := (P.active_iff i t).mp (P.input.mem_live.mp hi)
    have aj := (P.active_iff j t).mp (P.input.mem_live.mp hj)
    refine disjoint_left.mpr ?_
    intro c hci hcj
    have := mem_Ico.mp hci
    have := mem_Ico.mp hcj
    rcases hp.apart ai aj hne with h | h <;> omega
  rw [occupied, card_biUnion hd, Nat.cast_sum, Instance.load]
  exact sum_congr rfl fun j _ => by rw [Nat.card_Ico, Nat.add_sub_cancel_left, P.integral j]

theorem Packed.occupied_card (hp : P.Packed y H) (load : P.input.load t = K) :
    (P.occupied y t).card = K :=
  Nat.cast_inj.mp ((hp.occupied_load t).trans load)

/-- Supply the tested intervals and the times of full load. The packing
determines the cell sets used in the loss count. -/
def Packed.scan (hp : P.Packed y (K+D)) (times : Fin L → ℕ)
    (full : ∀ j, P.input.load (times j) = K) (tested : Finset ℕ) (lo hi : ℕ → ℕ)
    (top : ∀ p ∈ tested, hi p ≤ K+D)
    (apart : ∀ p ∈ tested, ∀ q ∈ tested, p ≠ q → hi p ≤ lo q ∨ hi q ≤ lo p) :
    Spacing.Scan K D L where
  tested := tested
  lo := lo
  hi := hi
  top := top
  apart := apart
  busy j := P.occupied y (times j)
  inside j := hp.occupied_subset (times j)
  load j := hp.occupied_card (full j)

end DSA.Hardness.Prefix
