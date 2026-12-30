/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallCollect
public import DSA.SmallDenominator

@[expose] public section

/-!
# Rounding in the preceding block

The digit m is shared across the dyadic bands. Its selected denominator
lies in the preceding q-block, so rounding is upward and costs at most
a factor of 1 + 2/q³.
-/
namespace DSA.Box.Fine
open DSA.Small (select domain exceptions choices interval factors)
open Algorithm (level)

def index (q : ℕ) (h x : ℚ) := Algorithm.denominator (q^3) h x - 1
def height (q : ℕ) (h : ℚ) := block (q^4) h
def last (q : ℕ) (h : ℚ) (d : ℕ) := height q h / d
def pair (q : ℕ) (h : ℚ) (d c : ℕ) := last q h d / c
def entry (q : ℕ) (h : ℚ) (m : ℕ) := height q h / Small.denominator q m

def firstKey (q m : ℕ) := (select q m).1
def midKey (q m : ℕ) := (select q m).2.1
def endKey (q m : ℕ) := (select q m).2.2

variable {q m : ℕ} {h x : ℚ}

theorem cube (hq : 2 ≤ q) : 8 ≤ q^3 := Nat.pow_le_pow_left hq 3

theorem height_pos (hq : 2 ≤ q) (hh : 0 < h) : 0 < height q h := by
  unfold height block
  have : 0 < q := by omega
  positivity

theorem key_bounds (hq : 2 ≤ q) (hm : m ∈ domain q) :
    0 < firstKey q m ∧ firstKey q m ≤ 4*q^3 ∧ midKey q m ∈ factors q ∧
      endKey q m ∈ (1 :: interval q) := by
  have hp := Small.positive hq hm
  refine ⟨hp.1,?_⟩
  by_cases he : choices q m = []
  · unfold firstKey midKey endKey
    rw [Small.fallback (by omega) he]
    exact ⟨(Small.mem_domain.mp hm).2.2.le,Small.mem_factors.mpr ⟨le_rfl,show q < 2*q by omega⟩,
      List.mem_cons_self ..⟩
  obtain ⟨ha,hc,hd⟩ := Small.regular_bound hq hm (fun h => he (Finset.mem_filter.mp h).2)
  exact ⟨ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))),
    hc,List.mem_cons_of_mem _ (Small.mem_interval.mpr hd)⟩

theorem den_pos (hq : 2 ≤ q) (hm : m ∈ domain q) : 0 < Small.denominator q m := by
  obtain ⟨ha,hc,hd⟩ := Small.positive hq hm
  exact Nat.mul_pos ha (Nat.mul_pos hc hd)

theorem first_height (hq : 2 ≤ q) (hm : m ∈ domain q) (h : ℚ) :
    firstKey q m * entry q h m = pair q h (endKey q m) (midKey q m) := by
  obtain ⟨ha,hc,hd⟩ := Small.positive hq hm
  unfold firstKey entry pair last midKey endKey Small.denominator Small.value
  push_cast
  field_simp

theorem index_mem (hq : 2 ≤ q) (hx : 0 < x) (hh : x ≤ h) :
    index q h x ∈ domain q := by
  have hp := cube hq
  obtain ⟨hl,hu,_⟩ := Algorithm.round_spec (p := q^3) (by omega) hx hh
  unfold index
  rw [Small.mem_domain]
  omega

theorem round_bound (hq : 2 ≤ q) (hx : 0 < x) (hh : x ≤ h) :
    Near (q^3) (entry q h (index q h x) / 2^level h x) x := by
  let j := level h x
  let m := index q h x
  let k := Small.denominator q m
  let y := block (q^3) h / (2^j*x)
  have hp := cube hq
  have hq0 : 0 < q := by omega
  have hpos := hx.trans_le hh
  have hy : 0 ≤ y := by unfold y block; positivity
  have hm : m ∈ domain q := index_mem hq hx hh
  have hk : 0 < k := den_pos hq hm
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hm' : q^3 ≤ m := by have := (Small.mem_domain.mp hm).1; omega
  have hf : ⌊y⌋₊ = m+1 := by
    have := (Algorithm.round_spec (p := q^3) (by omega) hx hh).1
    change Algorithm.denominator (q^3) h x = Algorithm.denominator (q^3) h x - 1 + 1
    omega
  have hl : (m:ℚ)+1 ≤ y := by
    have := Nat.floor_le hy
    rw [hf,Nat.cast_add,Nat.cast_one] at this
    exact this
  have hu : y ≤ (m:ℚ)+1+1 := by
    have := Nat.lt_floor_add_one y
    rw [hf,Nat.cast_add,Nat.cast_one] at this
    exact this.le
  obtain ⟨h₁,h₂⟩ := Small.block hq0 m
  have h₃ : (m:ℚ)*q ≤ k := by exact_mod_cast h₁
  have h₄ : (k:ℚ) ≤ (m:ℚ)*q + q := by exact_mod_cast h₂.le
  have hl' : 1 ≤ y*q/k := (one_le_div hk').mpr (by
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℚ) q)])
  have hu' : y*q/k ≤ factor (q^3) := by
    calc
      _ ≤ ((k:ℚ)+2*q)/k := div_le_div_of_nonneg_right (by
        linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℚ) q)]) hk'.le
      _ = 1+2*q/(k:ℚ) := by rw [add_div,div_self hk'.ne']
      _ ≤ _ := by
        unfold factor
        apply add_le_add_right
        rw [div_le_div_iff₀ hk' (by positivity)]
        have h₅ : (((q^3:ℕ):ℚ))*q ≤ k :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hm') (Nat.cast_nonneg q)).trans h₃
        linarith
  have hw : entry q h m / 2^j = y*q/k*x := by
    change (height q h / k)/2^j = _
    unfold height y block
    push_cast
    field_simp
  change Near (q^3) (entry q h m / 2^j) x
  rw [hw]
  exact ⟨le_mul_of_one_le_left hx.le hl',mul_le_mul_of_nonneg_right hu' hx.le⟩

end DSA.Box.Fine
