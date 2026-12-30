/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FillerPlace
public import DSA.Hardness.Embed

@[expose] public section

/-!
## Splitting short requests

A piece retains the label of the original request and has an additional
index. Short requests get one piece per cell. Every other request gets
a single piece of its original height. The pieces inherit the lifetime,
but a packing need not keep them together.
-/

namespace DSA.Hardness.Prefix
open Finset Spacing

variable {J I : Type} (P : Prefix J) (c : ℕ)

def copies (j : J) : ℕ := if P.height j ≤ c then P.height j else 1

def partHeight (j : J) : ℕ := if P.height j ≤ c then 1 else P.height j

abbrev Parts := Σ j : J, Fin (P.copies c j)

def splitAt : Prefix (P.Parts c) where
  T := P.T
  start i := P.start i.1
  stop i := P.stop i.1
  height i := P.partHeight c i.1
  red i := P.red i.1
  valid i := P.valid i.1
  pos i := by
    unfold partHeight
    split
    · exact Nat.zero_lt_one
    · exact P.pos _
  endBy i := P.endBy i.1

theorem part_inside (j : J) (k : Fin (P.copies c j)) :
    k.val + P.partHeight c j ≤ P.height j := by
  have hk := k.isLt
  unfold copies at hk
  unfold partHeight
  split_ifs at * <;> omega

theorem part_apart (j : J) (k l : Fin (P.copies c j)) (ne : k ≠ l) :
    Separate k.val (P.partHeight c j) l.val (P.partHeight c j) := by
  have hk := k.isLt
  have hl := l.isLt
  unfold copies at hk hl
  unfold partHeight Separate
  split_ifs at * <;> omega

section Counts
variable [Fintype J]

/-- At every time the live pieces have the same total height as the
original live requests, including at a simultaneous arrival and departure. -/
theorem split_load (t : ℚ) : (P.splitAt c).input.load t = P.input.load t := by
  simp only [Instance.load, Instance.live, sum_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  change (∑ _ : Fin (P.copies c j), if P.input.Active j t then
    (P.partHeight c j : ℚ) else 0) = if P.input.Active j t then (P.height j : ℚ) else 0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases live : P.input.Active j t
  · by_cases h : P.height j ≤ c <;> simp [live, copies, partHeight, h]
  · simp [live]

theorem split_peak : (P.splitAt c).input.peak = P.input.peak := by
  apply le_antisymm
  · apply Instance.peak_le
    intro t
    rw [P.split_load]
    exact P.input.load_le_peak t
  · apply Instance.peak_le
    intro t
    rw [← P.split_load c]
    exact (P.splitAt c).input.load_le_peak t

theorem split_card :
    Fintype.card (P.Parts c) = ∑ j, P.copies c j := by
  rw [Fintype.card_sigma]
  simp

/-- The expanded description is polynomial in the number of requests
and the peak, irrespective of how large a cutoff is specified. -/
theorem split_card_le {K : ℕ} (hk : P.input.peak ≤ (K : ℚ)) :
    Fintype.card (P.Parts c) ≤ Fintype.card J * K := by
  have bound (j : J) : P.copies c j ≤ K := by
    have h := (P.input.height_le_peak j).trans hk
    rw [P.integral j, Nat.cast_le] at h
    have := P.pos j
    unfold copies
    split <;> omega
  rw [P.split_card]
  simpa using sum_le_sum (s:=univ) (fun j _ => bound j)

theorem split_extra (K t : ℕ) :
    (P.splitAt c).extraCount K t = P.extraCount K t := by
  have h := P.split_load c t
  rw [load_nat, load_nat, Nat.cast_inj] at h
  rw [extraCount, extraCount, h]

end Counts

/-- Refine each interval of an integral packing into disjoint subintervals
with the same lifetime. Different requests may use different refinements. -/
theorem Packed.refine_cells {P : Prefix J} {y : J → ℕ} {H : ℕ}
    (hp : P.Packed y H) (Q : Prefix I) (owner : I → J) (d : I → ℕ)
    (start : ∀ i, Q.start i = P.start (owner i))
    (stop : ∀ i, Q.stop i = P.stop (owner i))
    (inside : ∀ i, d i + Q.height i ≤ P.height (owner i))
    (apart : ∀ i j, i ≠ j → owner i = owner j →
      Separate (d i) (Q.height i) (d j) (Q.height j)) :
    Q.Packed (fun i => y (owner i) + d i) H := by
  refine ⟨hp.nonneg, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    rw [Q.integral i, Rat.cast_natCast]
    have h := hp.top_nat (owner i)
    have h' := inside i
    exact_mod_cast (show y (owner i) + d i + Q.height i ≤ H by omega)
  · intro i j ne meet
    rw [Q.integral i, Q.integral j, Rat.cast_natCast, Rat.cast_natCast]
    suffices h : y (owner i) + d i + Q.height i ≤ y (owner j) + d j ∨
        y (owner j) + d j + Q.height j ≤ y (owner i) + d i by exact_mod_cast h
    by_cases eq : owner i = owner j
    · have h := apart i j ne eq
      unfold Separate at h
      rw [eq]
      omega
    · have hm : P.input.Meet (owner i) (owner j) := by
        simpa only [Instance.Meet, input, start, stop] using meet
      have sep := hp.sep _ _ eq hm
      rw [P.integral _, P.integral _, Rat.cast_natCast, Rat.cast_natCast] at sep
      have hn : y (owner i) + P.height (owner i) ≤ y (owner j) ∨
          y (owner j) + P.height (owner j) ≤ y (owner i) := by exact_mod_cast sep
      have := inside i
      have := inside j
      omega

/-- A request that is split after packing may keep its own consecutive cells. -/
theorem split_in_place {y : J → ℕ} {H : ℕ} (hp : P.Packed y H) :
    (P.splitAt c).Packed (fun i => y i.1 + i.2.val) H := by
  apply hp.refine_cells (P.splitAt c) Sigma.fst (fun i => i.2.val)
    (fun _ => rfl) (fun _ => rfl) (fun i => P.part_inside c i.1 i.2)
  rintro ⟨j,k⟩ ⟨j',k'⟩ ne (e : j = j')
  subst j'
  exact P.part_apart c j k k' (fun h => ne (by rw [h]))

end DSA.Hardness.Prefix
