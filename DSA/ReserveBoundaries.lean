/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Deterministic period boundaries

The row count S^400 is divisible by the period parameter J = S^8.
Give each residue modulo J an equal number of rows. A row uses the same
residue at every boundary, in every copy and at every time scale.
Exactly 2J units separate consecutive boundaries. A neighborhood of
radius 40 then meets boundaries in at most an 81/J fraction of the rows.
No fixing or concentration estimate is needed for the boundaries.
-/

@[expose] public section

namespace DSA.Reserve.Boundary

open Finset

abbrev Rows (J n : ℕ) := Fin J × Fin n

variable {J n p S : ℕ}

/-- The chosen integer is among the first J integers starting at 2Jb. -/
def cut (r : Rows J n) (b : ℤ) := (r.1.val : ℤ) + (J : ℤ) * (2*b)

theorem legal (r : Rows J n) (b : ℤ) :
    2 * (J : ℤ) * b ≤ cut r b ∧ cut r b < 2 * (J : ℤ) * b + J := by
  rw [cut, show (J : ℤ) * (2*b) = 2 * (J : ℤ) * b by ring]
  omega

theorem spacing (r : Rows J n) (b : ℤ) : cut r (b+1) - cut r b = 2 * (J : ℤ) := by
  unfold cut
  ring

theorem residue (r : Rows J n) (b : ℤ) : (cut r b) % J = (r.1.val : ℤ) := by
  rw [cut,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]

def offsets (J : ℕ) (t : ℤ) := (Icc (t-40) (t+40)).image (fun z => z % (J : ℤ))

def nearby (J n : ℕ) (t : ℤ) : Finset (Rows J n) :=
  (univ.filter fun i : Fin J => (i.val : ℤ) ∈ offsets J t) ×ˢ univ

theorem nearby_card (J n : ℕ) (t : ℤ) : (nearby J n t).card ≤ 81 * n := by
  have ho : (offsets J t).card ≤ 81 := by
    apply card_image_le.trans
    rw [Int.card_Icc]
    omega
  rw [nearby,card_product,card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  apply le_trans _ ho
  apply card_le_card_of_injOn (fun i : Fin J => (i.val : ℤ))
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.ext (Int.ofNat_inj.mp he)

theorem mem_nearby {r : Rows J n} {b t : ℤ} (h₁ : t-40 ≤ cut r b) (h₂ : cut r b ≤ t+40) :
    r ∈ nearby J n t := by
  apply mem_product.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,mem_univ _⟩
  exact mem_image.mpr ⟨cut r b,mem_Icc.mpr ⟨h₁,h₂⟩,residue r b⟩

/-- A lifetime that contains the slot, spans at most 40 units and crosses
a cut has its home row in the set above. -/
theorem crossing {r : Rows J n} {b t l h : ℤ}
    (ht : l ≤ t) (ht' : t ≤ h) (hd : h - l ≤ 40)
    (hl : l < cut r b) (hh : cut r b ≤ h) : r ∈ nearby J n t :=
  mem_nearby (b := b) (by omega) (by omega)

def atSlot (J n : ℕ) (t : Fin p → ℤ) : Finset (Rows J n) :=
  univ.biUnion fun i => nearby J n (t i)

theorem count (J n : ℕ) (t : Fin p → ℤ) : (atSlot J n t).card ≤ p * (81*n) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := univ) (fun i _ => nearby_card J n (t i))).trans
  simp

/-- Number of rows and maximum number affected at a slot at the
parameters of the scheme. -/
theorem parameters (hS : 8 ≤ S) (hp : p ≤ S) (t : Fin p → ℤ) :
    Fintype.card (Rows (S^8) (S^392)) = S^400 ∧
    (atSlot (S^8) (S^392) t).card * S ≤ S^400 := by
  have hs : 0 < S := by omega
  have h₁ : 81 ≤ S^6 := le_trans (by decide : 81 ≤ 8^6) (Nat.pow_le_pow_left hS 6)
  constructor
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  · apply (Nat.mul_le_mul_right _ (count _ _ _)).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp (Nat.mul_le_mul_right _ h₁))).trans
    rw [← pow_add, ← pow_succ', ← pow_succ]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Simultaneous width charged to boundary crossings. The only load
assumption is that the active envelopes in any row fit its width. -/
theorem loss (hS : 8 ≤ S) (hp : p ≤ S) (t : Fin p → ℤ)
    (load : Rows (S^8) (S^392) → K)
    (hrow : ∀ r, load r ≤ 1 / (S : K)^400)
    (hcross : ∀ r, 0 < load r → ∃ (i : Fin p) (b l h : ℤ),
      l ≤ t i ∧ t i ≤ h ∧ h - l ≤ 40 ∧ l < cut r b ∧ cut r b ≤ h) :
    ∑ r, load r ≤ 1 / (S : K) := by
  have hs : 0 < S := by omega
  have hs' := Nat.cast_pos (α := K) |>.mpr hs
  let s := atSlot (S^8) (S^392) t
  have hmem (r) (hr : 0 < load r) : r ∈ s := by
    obtain ⟨i,b,l,h,h₁,h₂,h₃,h₄,h₅⟩ := hcross r hr
    exact mem_biUnion.mpr ⟨i,mem_univ _,crossing h₁ h₂ h₃ h₄ h₅⟩
  have hw (r) : load r ≤ if r ∈ s then 1 / (S : K)^400 else 0 := by
    split
    · exact hrow r
    · exact le_of_not_gt fun h => ‹r ∉ s› (hmem r h)
  apply (sum_le_sum (s := univ) (fun r _ => hw r)).trans
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hs', one_mul]
  exact_mod_cast (parameters hS hp t).2

end DSA.Reserve.Boundary
