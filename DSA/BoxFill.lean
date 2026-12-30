/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxOrdinary
public import DSA.BoxSmall

@[expose] public section

/-!
# Filling the ordinary boxes and checking auxiliary box sizes

A weighted rank belongs to the box containing its lower endpoint. This
needs at most one extra nominal height in a group, and an individual
request can protrude by at most its own height. For auxiliary boxes we
check the exact small-request threshold instead.
-/

namespace DSA.Box

open Finset

variable {ι : Type} (X : Instance ι)

/-- All boxes in the group have the same hull. These are their contents
and the internal packing, before choosing a destination. -/
structure Filling (A : Finset ι) (B ε : ℚ) (box : ι → ℕ) (y : ι → ℚ) : Prop where
  length : (A.image box).card ≤ A.card
  nominal : ((A.image box).card : ℚ) * B ≤ (∑ i ∈ A, X.height i) + B
  bottom : ∀ i ∈ A, 0 ≤ y i
  top : ∀ i ∈ A, y i + X.height i ≤ B+ε
  sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → box i = box j →
    y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i

theorem fill (A : Finset ι) {B ε : ℚ} (hB : 0 < B) (hh : ∀ i ∈ A, X.height i ≤ ε) :
    ∃ box y, Filling X A B ε box y := by
  obtain ⟨r,hr⟩ := ranked X A (fun _ => 0)
  let box := fun i => ⌊r i / B⌋₊
  let y := fun i => r i - (box i : ℚ)*B
  let w := ∑ i ∈ A, X.height i
  have hw : 0 ≤ w := sum_nonneg (fun i _ => (X.pos i).le)
  refine ⟨box,y,⟨card_image_le,?_,?_,?_,?_⟩⟩
  · have hs : A.image box ⊆ range (⌊w / B⌋₊ + 1) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      have h := (le_add_of_nonneg_right (X.pos i).le).trans (hr.high i hi)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right h hB.le)))
    have hc : ((A.image box).card : ℚ) ≤ ↑⌊w/B⌋₊ + (1:ℚ) := by
      have h := card_le_card hs
      rw [card_range] at h
      exact_mod_cast h
    apply (mul_le_mul_of_nonneg_right hc hB.le).trans
    rw [add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg hw hB.le))) _
  · intro i hi
    exact sub_nonneg.mpr ((le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg (hr.low _ hi) hB.le)))
  · intro i hi
    have hu : r i / B < (box i : ℚ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hB] at hu
    unfold y
    linarith [hh i hi]
  · intro i hi j hj hij he
    unfold y
    rw [he]
    rcases hr.sep i hi j hj hij with h | h <;> [left; right] <;> linarith

theorem protrusion {τ : ℚ} (ht : 0 < τ) (h1 : τ ≤ 1) :
    τ^18 + τ^40 ≤ (1+τ)*τ^18 := by
  have h : τ^40 ≤ τ^19 := pow_le_pow_of_le_one ht.le h1 (by decide)
  linarith

/-- Sufficient smallness for the auxiliary boxes, with no asymptotic constants. -/
theorem auxiliary_small {τ : ℚ} (ht : 0 < τ) (h1 : τ ≤ 1/1000) :
    τ^40 ≤ rho τ * τ^18 := by
  have ho : (order τ : ℚ) ≤ 33/τ := by
    have ha : (order τ : ℚ) < 32/τ + 1 := Nat.ceil_lt_add_one (by positivity)
    apply ha.le.trans
    field_simp
    linarith
  have hp : (0 : ℚ) < order τ := by
    exact_mod_cast (show 0 < order τ from Nat.ceil_pos.mpr (by positivity))
  rw [rho,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have he : τ^40 * (2 * 10^13 * (order τ : ℚ)^7) ≤ τ^40 * (2 * 10^13 * (33/τ)^7) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le ho _) (by norm_num)) (by positivity)
  apply he.trans
  have h14 : τ^14 ≤ (1/1000:ℚ)^14 := pow_le_pow_left₀ ht.le h1 _
  have hn : 2*10^13*33^7*τ^14 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h14 (by norm_num : (0:ℚ) ≤ 2*10^13*33^7)).trans (by norm_num)
  calc
    _ = (2*10^13*33^7*τ^14)*τ^19 := by field_simp
    _ ≤ τ^19 := mul_le_of_le_one_left (by positivity) hn
    _ = _ := by ring

end DSA.Box
