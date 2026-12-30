/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Heights

@[expose] public section

/-!
# Height restrictions of the unfilled reduction

All three suffix heights occur at the first checkpoint and are smaller
than every prefix height. Consequently both the number of distinct
heights and the two extrema can be stated exactly.
-/

namespace DSA.Hardness.Prefix
open Finset Tests

theorem splice_heights {J I : Type} [Fintype J] [Fintype I] (P : Prefix J) (S : Prefix I) :
    (P.splice S).heights = P.heights ∪ S.heights := by
  ext x
  rw [mem_union,mem_heights,mem_heights,mem_heights]
  constructor
  · rintro ⟨j | i,rfl⟩
    · exact .inl ⟨j,rfl⟩
    · exact .inr ⟨i,rfl⟩
  · rintro (⟨j,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr i,rfl⟩

namespace Scale

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) (v W : Fin 3 → Fin m → Fin q)

theorem tests_heights :
    (p.tests v W).tape.heights = {210*L-1,210*L,210*L+1} := by
  ext x
  simp only [mem_heights, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    have h : 210*L-1 ≤ (p.tests v W).tape.height i ∧
        (p.tests v W).tape.height i ≤ 210*L+1 :=
      compile_bounds _ _ _ _ _ i
    omega
  · let r : Fin m := ⟨0,p.rows_pos⟩
    have h := (p.prepared v W).initial_height (n := 0) (by decide)
    rintro (rfl | rfl | rfl)
    · exact ⟨_,h 1 r⟩
    · exact ⟨_,h 2 r⟩
    · exact ⟨_,h 0 r⟩

theorem front_min (j : p.front.J) : 360*L ≤ p.front.P.height j := by
  rw [show 360*L = 3*(120*L) by omega]
  exact build_min _ _ _ j

theorem reduction_heights :
    (p.reduction v W).heights = p.front.P.heights ∪ {210*L-1,210*L,210*L+1} :=
  (splice_heights _ _).trans (congrArg (p.front.P.heights ∪ ·) (p.tests_heights v W))

theorem distinct :
    (p.reduction v W).heights.card = 5*(ℓ-z)+10 := by
  have hp := p.pos
  have hd : Disjoint p.front.P.heights {210*L-1,210*L,210*L+1} := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j,rfl⟩ := mem_heights.mp hx
    have := p.front_min j
    simp only [mem_insert, mem_singleton] at hx'
    omega
  have hc : p.front.P.heights.card = 5*(ℓ-z)+7 :=
    build_distinct_exact p.nonzero _ _
  rw [p.reduction_heights, card_union_of_disjoint hd, hc,
    card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_pair (by omega)]

theorem minimum :
    IsLeast (↑(p.reduction v W).heights : Set ℕ) (210*L-1) := by
  rw [p.reduction_heights]
  constructor
  · simp
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,rfl⟩ := mem_heights.mp hx
      exact le_trans (by omega) (p.front_min j)
    · simp only [mem_insert, mem_singleton] at hx
      omega

include p in
theorem largest_mul : largest (ℓ-z) (120*L) * 3^z = 3*K := by
  rw [p.cap, capacity, length, p.heads, largest]
  ring

include p in
theorem largest_eq : largest (ℓ-z) (120*L) = 3*K/3^z := by
  rw [← p.largest_mul, Nat.mul_div_cancel _ (by positivity)]

theorem maximum :
    IsGreatest (↑(p.reduction v W).heights : Set ℕ) (3*K/3^z) := by
  rw [p.reduction_heights, ← p.largest_eq]
  obtain ⟨j,hj⟩ := p.spec.attains p.nonzero
  constructor
  · exact mem_union_left _ (mem_heights.mpr ⟨j,hj⟩)
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,rfl⟩ := mem_heights.mp hx
      exact p.spec.max i
    · have h := p.front_min j
      have := p.pos
      simp only [mem_insert, mem_singleton] at hx
      omega

include p in
theorem width_lower : L ≤ 3^z :=
  (Nat.le_pow_clog (by decide : 1 < 3) L).trans
    (Nat.pow_le_pow_right (by decide) (by rw [p.start]; exact le_max_right _ _))

include p in
/-- Cross-multiplied maximum bounds using the bit length of the row count. -/
theorem largest_bounds : K ≤ (3*K/3^z)*L ∧ (3*K/3^z)*L ≤ 3*K := by
  rw [← p.largest_eq]
  have h := p.largest_mul
  have hl := Nat.mul_le_mul_left (largest (ℓ-z) (120*L)) p.width_lower
  have hu := Nat.mul_le_mul_left (largest (ℓ-z) (120*L)) p.levels.2.2
  rw [← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc] at hu
  omega

include p in
theorem clog_bounds : L ≤ Nat.clog 2 K ∧ Nat.clog 2 K ≤ 13*L := by
  obtain ⟨hp,_,hlo,hhi,_⟩ := peak_bounds p.size p.bits p.peak
  constructor
  · rw [p.bits]
    exact Nat.clog_mono_right 2 ((Nat.le_mul_of_pos_left _ (by omega)).trans hlo)
  · apply Nat.clog_le_of_le_pow
    calc
      K ≤ 1680*m*L := hhi
      _ ≤ 2^11 * 2^L * 2^L :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide)
          (by rw [p.bits]; exact Nat.le_pow_clog (by decide) m)) Nat.lt_two_pow_self.le
      _ = 2^(11+L+L) := by rw [pow_add,pow_add]
      _ ≤ 2^(13*L) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Logarithmic bounds for the number of heights, the minimum and the
maximum, in terms of the peak alone. -/
theorem logarithmic :
    (p.reduction v W).heights.card ≤ 5*Nat.clog 2 K+10 ∧
    (∀ i, 16*Nat.clog 2 K ≤ (p.reduction v W).height i) ∧
    K ≤ (3*K/3^z)*Nat.clog 2 K ∧ (3*K/3^z)*Nat.clog 2 K ≤ 39*K := by
  obtain ⟨hl,hu⟩ := p.clog_bounds
  obtain ⟨hb,ht⟩ := p.largest_bounds
  refine ⟨?_,?_,hb.trans (Nat.mul_le_mul_left _ hl),?_⟩
  · rw [p.distinct]
    have := p.rounds
    omega
  · intro i
    have hm : 210*L-1 ≤ (p.reduction v W).height i :=
      (p.minimum v W).2 (mem_heights.mpr ⟨i,rfl⟩)
    omega
  · have h := Nat.mul_le_mul_left (3*K/3^z) hu
    rw [← Nat.mul_assoc, Nat.mul_comm _ 13, Nat.mul_assoc] at h
    omega

end Scale
end DSA.Hardness.Prefix
