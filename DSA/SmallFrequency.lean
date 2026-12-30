/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallSpacing

@[expose] public section

/-!
# Frequencies of bounded denominator

Intersection of grids is governed by the GCD. Distinct frequencies
of denominator at most M are separated modulo one by at least 1/M².
-/
namespace DSA.Small
open Finset

def grid (b : ℕ) := (range b).image fun j : ℕ => (j:ℚ)/b
def modes (b : ℕ) := (grid b).erase 0
def spectrum (B : Finset ℕ) := B.biUnion modes

variable {b c : ℕ} {x y : ℚ}

theorem mem_grid (hb : 0 < b) : x ∈ grid b ↔
    0 ≤ x ∧ x < 1 ∧ ∃ z : ℤ, x*b = z := by
  have hp : (0:ℚ) < b := by exact_mod_cast hb
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨by positivity, (div_lt_one hp).mpr (by exact_mod_cast mem_range.mp hi), i,?_⟩
    rw [div_mul_cancel₀ _ hp.ne']; simp
  · rintro ⟨hx,hx',z,hz⟩
    have hz' : 0 ≤ z := by exact_mod_cast (show (0:ℚ) ≤ z by rw [← hz]; positivity)
    have hz'' : z < b := by
      exact_mod_cast (show (z:ℚ) < b by rw [← hz]; exact mul_lt_of_lt_one_left hp hx')
    refine mem_image.mpr ⟨z.toNat,mem_range.mpr (by omega),?_⟩
    rw [div_eq_iff hp.ne',hz]
    exact_mod_cast Int.toNat_of_nonneg hz'

theorem grid_origin (hb : 0 < b) : 0 ∈ grid b :=
  (mem_grid hb).mpr ⟨le_rfl,zero_lt_one,0,by simp⟩

theorem mem_modes (hb : 0 < b) : x ∈ modes b ↔
    0 < x ∧ x < 1 ∧ ∃ z : ℤ, x*b = z := by
  rw [modes,mem_erase,mem_grid hb]
  exact ⟨fun h => ⟨lt_of_le_of_ne h.2.1 h.1.symm,h.2.2⟩,
    fun h => ⟨h.1.ne',h.1.le,h.2⟩⟩

theorem modes_inter (hb : 0 < b) (hc : 0 < c) : modes b ∩ modes c ⊆ modes (b.gcd c) := by
  intro t ht
  obtain ⟨hx,hy⟩ := mem_inter.mp ht
  obtain ⟨ht₁,ht₂,u,hu⟩ := (mem_modes hb).mp hx
  obtain ⟨_,_,v,hv⟩ := (mem_modes hc).mp hy
  refine (mem_modes (Nat.gcd_pos_of_pos_left c hb)).mpr
    ⟨ht₁,ht₂,u * b.gcdA c + v * b.gcdB c,?_⟩
  have he : (b.gcd c : ℚ) = b * (b.gcdA c : ℚ) + c * (b.gcdB c : ℚ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab b c
  rw [he,mul_add,← mul_assoc,← mul_assoc,hu,hv]
  push_cast
  rfl

theorem spaced_pair (hb : 0 < b) (hc : 0 < c)
    (hx : x ∈ modes b) (hy : y ∈ modes c) (hlt : x < y) {N : ℕ} (hn : b*c ≤ N) :
    1 ≤ (N:ℚ)*(y-x) ∧ 1 ≤ (N:ℚ)*(1-(y-x)) := by
  obtain ⟨hx₁,_,u,hu⟩ := (mem_modes hb).mp hx
  obtain ⟨_,hy₂,v,hv⟩ := (mem_modes hc).mp hy
  have hd : (b:ℚ)*c*(y-x) = (↑((b:ℤ)*v - (c:ℤ)*u) : ℚ) := by
    push_cast
    rw [← hu,← hv]
    ring
  have hd' : (b:ℚ)*c*(1-(y-x)) = (↑((b:ℤ)*c - ((b:ℤ)*v - (c:ℤ)*u)) : ℚ) := by
    rw [mul_sub,mul_one,hd,Int.cast_sub,Int.cast_mul]
    push_cast
    rfl
  have aux {a : ℚ} (ha : 0 < a) {z : ℤ} (he : (b:ℚ)*c*a = z) : 1 ≤ (N:ℚ)*a := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (b:ℚ)*c ≤ N by exact_mod_cast hn) ha.le)
    rw [he]
    have hz : (0:ℤ) < z := by exact_mod_cast (show (0:ℚ) < z by rw [← he]; positivity)
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  exact ⟨aux (by linarith) hd,aux (by linarith) hd'⟩

theorem spectrum_spaced {M N : ℕ} {B : Finset ℕ} (h : ∀ b ∈ B, 0 < b ∧ b ≤ M)
    (hn : M^2 ≤ N) : Spaced (spectrum B) N := by
  intro x hx y hy hlt
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
  obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hy
  rw [pow_two] at hn
  exact spaced_pair (h b hb).1 (h c hc).1 hx hy hlt
    ((Nat.mul_le_mul (h b hb).2 (h c hc).2).trans hn)

theorem grid_sum (hb : 0 < b) (t : ℤ) :
    ∑ x ∈ grid b, wave (x*t) = if (b:ℤ) ∣ t then (b:ℂ) else 0 := by
  have hp : (b:ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← orthogonal hb,grid,sum_image,kernel]
  · apply sum_congr rfl
    intro x _
    congr 1
    ring
  · intro i _ j _ he
    exact_mod_cast (div_left_inj₀ hp).mp he

end DSA.Small
