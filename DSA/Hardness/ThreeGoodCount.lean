/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Spacing

@[expose] public section

/-!
# Counting good initial blocks

A discarded wall can meet at most two initial blocks. An uncovered
final position can affect only one. We count the remaining defect,
a shortage of retained walls, by summing the unused places in the
initial blocks.
-/

namespace DSA.Hardness.Three
open Finset

/-- Among the blocks meeting the interval, at most one starts on each
side of p. No finiteness of the ambient indexing type is required. -/
theorem meet_le_two {J : Type} (y : J → ℕ)
    (sep : ∀ i j, i ≠ j → Spacing.Separate (y i) 32 (y j) 32)
    {p h : ℕ} (hh : h ≤ 32) (s : Finset J)
    (meet : ∀ j ∈ s, ¬ Spacing.Separate p h (y j) 32) : s.card ≤ 2 := by
  let side (i : J) := decide (y i ≤ p)
  have inj : Set.InjOn side ↑s := by
    intro i hi j hj eq
    by_contra ne
    have a := meet i hi
    have b := meet j hj
    have e : y i ≤ p ↔ y j ≤ p := by simpa [side] using eq
    unfold Spacing.Separate at a b
    rcases sep i j ne with h|h <;> omega
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans_eq Fintype.card_bool

variable {I J C : Type} {m D F : ℕ}

def inside (x : I → ℕ) (w : C → ℕ) (R : Finset C) (i : I) :=
  R.filter (fun c => x i ≤ w c ∧ w c + 5 ≤ x i + 32)

variable [Fintype I] [Fintype C] [DecidableEq C]

private theorem shortfall (x : I → ℕ) (w : C → ℕ) (R : Finset C)
    (size : Fintype.card I = m) (walls : Fintype.card C = 2*m)
    (lost : (univ \ R).card ≤ 2*F)
    (each : ∀ c ∈ R, ∃ i, c ∈ inside x w R i)
    (few : ∀ i, (inside x w R i).card ≤ 2) :
    (univ.filter (fun i => (inside x w R i).card < 2)).card ≤ 2*F := by
  have sub : R ⊆ univ.biUnion (inside x w R) := by
    intro c hc
    obtain ⟨i,hi⟩ := each c hc
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have places (i : I) : (inside x w R i).card +
      (if (inside x w R i).card < 2 then 1 else 0) ≤ 2 := by
    have := few i
    split <;> omega
  have h := sum_le_sum (s := univ) (fun i _ => places i)
  rw [sum_add_distrib, sum_const, card_univ, size, smul_eq_mul] at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ,walls] at lost
  rw [card_eq_sum_ones, sum_filter]
  omega

variable [Fintype J]

theorem good_count (x : I → ℕ) (w : C → ℕ) (y : J → ℕ) (R : Finset C)
    (size : Fintype.card I = m) (walls : Fintype.card C = 2*m)
    (sep : ∀ i j, i ≠ j → Spacing.Separate (x i) 32 (x j) 32)
    (lost : (univ \ R).card ≤ 2*F)
    (each : ∀ c ∈ R, ∃ i, c ∈ inside x w R i)
    (few : ∀ i, (inside x w R i).card ≤ 2)
    (top : ∀ i, x i+32 ≤ 32*m+D)
    (uncovered : (range (32*m+D) \ univ.biUnion (fun j => Ico (y j) (y j+32))).card ≤ D+32) :
    ∃ good : Finset I, m - good.card ≤ 6*F+D+32 ∧ ∀ i ∈ good,
      (inside x w R i).card = 2 ∧
      (∀ c, c ∉ R → Spacing.Separate (w c) 5 (x i) 32) ∧
      (∀ p ∈ Ico (x i) (x i+32), ∃ j, p ∈ Ico (y j) (y j+32)) := by
  classical
  let low := univ.filter (fun i => (inside x w R i).card < 2)
  let touch (c : C) := univ.filter (fun i => ¬ Spacing.Separate (w c) 5 (x i) 32)
  let blocked := (univ \ R).biUnion touch
  let holes := range (32*m+D) \ univ.biUnion (fun j => Ico (y j) (y j+32))
  let atCell (p : ℕ) := univ.filter (fun i => p ∈ Ico (x i) (x i+32))
  let missed := holes.biUnion atCell
  have short : low.card ≤ 2*F := shortfall x w R size walls lost each few
  have hit (c : C) : (touch c).card ≤ 2 :=
    meet_le_two x sep (p := w c) (by decide : 5 ≤ 32) (touch c) (fun _ hi => (mem_filter.mp hi).2)
  have hurt : blocked.card ≤ 4*F := by
    refine card_biUnion_le.trans ((sum_le_sum (fun c _ => hit c)).trans ?_)
    rw [sum_const,smul_eq_mul]
    omega
  have single (p : ℕ) : (atCell p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have ai := mem_Ico.mp (mem_filter.mp hi).2
    have aj := mem_Ico.mp (mem_filter.mp hj).2
    by_contra ne
    rcases sep i j ne with h|h <;> omega
  have miss : missed.card ≤ D+32 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun p _ => single p)).trans ?_)
    rw [sum_const,smul_eq_mul,mul_one]
    exact uncovered
  let bad := low ∪ blocked ∪ missed
  have small : bad.card ≤ 6*F+D+32 := by
    have first := card_union_le low blocked
    have second := card_union_le (low ∪ blocked) missed
    unfold bad
    omega
  refine ⟨univ \ bad,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ,size]
    omega
  intro i hi
  have good : i ∉ bad := (mem_sdiff.mp hi).2
  simp only [bad,mem_union,not_or] at good
  refine ⟨?_,?_,?_⟩
  · have := few i
    by_contra ne
    exact good.1.1 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  · intro c hc
    by_contra meet
    exact good.1.2 (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,meet⟩⟩)
  · intro p hp
    by_contra hn
    have free : p ∈ holes := by
      refine mem_sdiff.mpr ⟨mem_range.mpr ((mem_Ico.mp hp).2.trans_le (top i)),?_⟩
      intro h
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact hn ⟨j,hj⟩
    exact good.2 (mem_biUnion.mpr ⟨p,free,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)

end DSA.Hardness.Three
