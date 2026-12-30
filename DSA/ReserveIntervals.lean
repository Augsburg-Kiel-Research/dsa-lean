/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveVariation
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Sum

/-!
# Consecutive intervals for the simultaneous estimates

Mark all unit coordinates with a large variation window. Give every
marked unit its own label. Otherwise count the marked coordinates so
far and add the integer part of cumulative variation in units of ξ.
The sum of two monotone counters has a linear bound on the number of
values. Every unmarked interval still has small variation when enlarged
by the prescribed radius at both ends.
-/

@[expose] public section

namespace DSA.Reserve.Variation

open Finset

structure Partition where
  n : ℕ
  coord : ℕ → ℤ
  v : ℕ → ℚ
  ξ : ℚ
  radius : ℕ
  monotone : Monotone coord
  nonneg : ∀ i, 0 ≤ v i
  positive : 0 < ξ

namespace Partition

variable (P : Partition)

def marked : Finset ℤ :=
  ((range (P.n+1)).image P.coord).filter fun u => P.ξ < window P.v P.coord P.n P.radius u

def previous (i : ℕ) := P.marked.filter fun u => u ≤ P.coord i

def cumulative (i : ℕ) := ∑ t ∈ range P.n, if t < i then P.v t else 0

def part (i : ℕ) := ⌊P.cumulative i / P.ξ⌋₊

def code (i : ℕ) : ℤ ⊕ ℕ :=
  if P.coord i ∈ P.marked then .inl (P.coord i) else .inr ((P.previous i).card + P.part i)

theorem prev_mono {i j : ℕ} (h : i ≤ j) : P.previous i ⊆ P.previous j :=
  fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans (P.monotone h)⟩

theorem cumulative_nonneg (i : ℕ) : 0 ≤ P.cumulative i := by
  refine sum_nonneg fun t _ => ?_
  split <;> first | exact P.nonneg t | exact le_rfl

theorem part_mono : Monotone P.part := by
  intro i j h
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ P.positive.le
  apply sum_le_sum
  intro t _
  by_cases ht : t < i
  · rw [ite_eq_left ht, ite_eq_left (ht.trans_le h)]
  · rw [ite_eq_right ht]
    split <;> first | exact P.nonneg t | exact le_rfl

theorem part_small {i j : ℕ} (he : P.part i = P.part j) :
    P.cumulative j - P.cumulative i ≤ P.ξ := by
  have h := Nat.floor_le (div_nonneg (P.cumulative_nonneg i) P.positive.le)
  unfold part at he
  rw [he] at h
  have h' := (Nat.lt_floor_add_one (P.cumulative j / P.ξ)).trans_le
    (add_le_add_left h 1)
  rw [div_lt_iff₀ P.positive, add_mul, div_mul_cancel₀ _ P.positive.ne', one_mul] at h'
  linarith

theorem counters {i j : ℕ} (h : i ≤ j) (he : P.code i = P.code j)
    (hi : P.coord i ∉ P.marked) :
    P.coord j ∉ P.marked ∧ P.previous i = P.previous j ∧ P.part i = P.part j := by
  by_cases hj : P.coord j ∈ P.marked
  · simp [code,hi,hj] at he
  simp [code,hi,hj] at he
  have h₁ := card_le_card (P.prev_mono h)
  have h₂ := P.part_mono h
  exact ⟨hj,eq_of_subset_of_card_le (P.prev_mono h) (by omega),by omega⟩

/-- Fibers of the labels are intervals of slots. -/
theorem consecutive {i j k : ℕ} (hi : i ≤ j) (hj : j ≤ k) (he : P.code i = P.code k) :
    P.code i = P.code j := by
  by_cases h : P.coord i ∈ P.marked
  · have hk : P.coord k ∈ P.marked := by
      by_contra hn
      simp [code,h,hn] at he
    simp [code,h,hk] at he
    have eq := le_antisymm (P.monotone hi) ((P.monotone hj).trans_eq he.symm)
    simp [code,← eq,h]
  · obtain ⟨_,he₁,he₂⟩ := P.counters (hi.trans hj) he h
    have hp : P.previous i = P.previous j := Subset.antisymm (P.prev_mono hi)
      (by rw [he₁]; exact P.prev_mono hj)
    have ht := le_antisymm (P.part_mono hi) ((P.part_mono hj).trans_eq he₂.symm)
    have hn : P.coord j ∉ P.marked := by
      intro hm
      have hy : P.coord j ∈ P.previous i := by rw [hp]; exact mem_filter.mpr ⟨hm,le_rfl⟩
      have eq := le_antisymm (P.monotone hi) (mem_filter.mp hy).2
      exact h (eq ▸ hm)
    simp [code,h,hn,hp,ht]

theorem unmarked {i : ℕ} (hi : i ≤ P.n) (h : P.coord i ∉ P.marked) :
    window P.v P.coord P.n P.radius (P.coord i) ≤ P.ξ := by
  apply le_of_not_gt
  intro hh
  exact h (mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)),hh⟩)

/-- Variation between two slots, extended in both directions. -/
def enlarged (i j b : ℕ) :=
  ∑ t ∈ range P.n, if P.coord t ∈ Icc (P.coord i - b) (P.coord j + b) then P.v t else 0

theorem enlargement {i j b : ℕ} (hi : i ≤ j) (hj : j ≤ P.n) (hb : b ≤ P.radius)
    (he : P.code i = P.code j) (hn : P.coord i ∉ P.marked) :
    P.enlarged i j b ≤ 3 * P.ξ := by
  obtain ⟨hn',_,hp⟩ := P.counters hi he hn
  have h₁ := P.unmarked (hi.trans hj) hn
  have h₂ := P.unmarked hj hn'
  have h₃ := P.part_small hp
  have bound : P.enlarged i j b ≤
      window P.v P.coord P.n P.radius (P.coord i) +
      (P.cumulative j - P.cumulative i) +
      window P.v P.coord P.n P.radius (P.coord j) := by
    unfold enlarged window cumulative
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    have ht := P.nonneg t
    have hl' : t < i → P.coord t ≤ P.coord i := fun h => P.monotone h.le
    have hr' : j ≤ t → P.coord j ≤ P.coord t := fun h => P.monotone h
    simp only [mem_Icc]
    split_ifs <;> first | omega | linarith
  linarith

theorem code_count :
    ((range (P.n+1)).image P.code).card ≤ 2 * P.marked.card + P.part P.n + 1 := by
  let labels := P.marked.disjSum (range (P.marked.card + P.part P.n + 1))
  have hs : (range (P.n+1)).image P.code ⊆ labels := by
    apply image_subset_iff.mpr
    intro i hi
    have h₁ := card_le_card (show P.previous i ⊆ P.marked from filter_subset _ _)
    have h₂ := P.part_mono (Nat.le_of_lt_succ (mem_range.mp hi))
    unfold code
    split
    · exact inl_mem_disjSum.mpr ‹_›
    · exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))
  apply (card_le_card hs).trans
  unfold labels
  rw [card_disjSum,card_range]
  omega

end Partition

namespace Copy

variable {ι : Type} {A : Type*} [Fintype A] {m n S : ℕ}

def partition (C : Copy ι A m n) (w : A → ℚ) (hw : ∀ x, 0 ≤ w x)
    (coord : ℕ → ℤ) (hc : Monotone coord) (hS : 8 ≤ S) : Partition where
  n := n
  coord := coord
  v := C.variation w
  ξ := 1 / (S : ℚ)^120
  radius := 8*S^8
  monotone := hc
  nonneg := C.nonneg hw
  positive := by have : 0 < S := by omega
                 positivity

/-- At the parameters of the scheme, one copy needs at most S^200
representatives. The bound is independent of the number of its slots. -/
theorem representatives (C : Copy ι A m n) {w : A → ℚ} (hw : ∀ x, 0 ≤ w x)
    (h₁ : ∑ x, w x ≤ 1) (coord : ℕ → ℤ) (hc : Monotone coord)
    (hS : 8 ≤ S) (hm : m ≤ S) :
    let P := C.partition w hw coord hc hS
    ((range (n+1)).image P.code).card ≤ S^200 := by
  let P := C.partition w hw coord hc hS
  have hs : 0 < S := by omega
  have marked : P.marked.card ≤ S^132 :=
    C.possible hw h₁ coord hS hm P.marked (fun _ hu => (mem_filter.mp hu).2.le)
  have he : P.cumulative n = ∑ i ∈ range n, C.variation w i := by
    apply sum_congr rfl
    intro i hi
    exact ite_eq_left (mem_range.mp hi)
  have part : P.part n ≤ 2*S^121 := by
    have ht : P.cumulative n ≤ (S : ℚ)*2 := by
      rw [he]
      exact (C.total hw h₁).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by norm_num))
    have h := (Nat.floor_le (div_nonneg (P.cumulative_nonneg n) P.positive.le)).trans
      (div_le_div_of_nonneg_right ht P.positive.le)
    change ((P.part n : ℕ) : ℚ) ≤ (S : ℚ)*2 / (1 / (S : ℚ)^120) at h
    have heq : (S : ℚ)*2 / (1 / (S : ℚ)^120) = 2 * (S : ℚ)^121 := by
      rw [one_div, div_inv_eq_mul]
      ring
    rw [heq] at h
    exact_mod_cast h
  apply P.code_count.trans
  have h₁₂ := Nat.pow_le_pow_right hs (by decide : 121 ≤ 132)
  have h₁₃ := Nat.pow_pos (n := 132) hs
  have h₁₄ : 5*S^132 ≤ S^133 := by
    rw [Nat.mul_comm, pow_succ S 132]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_trans _ (Nat.pow_le_pow_right hs (by decide : 133 ≤ 200))
  change 2 * P.marked.card + P.part n + 1 ≤ _
  omega

end Copy

end DSA.Reserve.Variation
