/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMInterface
public import DSA.BoxCarry

@[expose] public section

/-!
# Integer parameters of a multilevel carry

Use the integer part of the encoded capacity divided by q^16 as
a common upper bound for all job heights. This sacrifices no job,
since each encoded job height is itself an integer. It leaves enough
room for all 2p additive error terms in the boxing estimate.
-/
namespace DSA.RAM.UnitHeap.Multi
open Box Box.Algorithm Grouping

structure Data (B W : ℕ) where
  n : ℕ
  s : ℕ
  q : ℕ
  τ : ℚ
  X : Instance ℕ
  l : ℕ → ℕ
  r : ℕ → ℕ
  h : ℕ → ℕ
  cap : ℕ
  ranked : Recover.Ranked X l r
  short : ∀ i < n, l i < W ∧ r i ≤ W
  capCode : Code s (τ^18) cap
  scaled : ∀ i < n, Code s (X.height i) (h i)
  nonempty : 0 < n
  positive : 0 < s
  lower : 0 < τ
  upper : τ ≤ 1/1000
  resolution : q = ⌈τ⁻¹⌉₊
  tiny : ∀ i < n, X.height i ≤ τ^40
  load : ∀ t, amount X (List.range n) t ≤ τ^18
  width_lower : (s+n+q+2)^256 ≤ W
  width_upper : W^8 ≤ B

namespace Data
variable {B W i j k : ℕ} (D : Data B W)

def p := 20*D.q
def M := D.cap/D.q^16
def H := (D.M:ℚ)/D.s
def J := D.s.size
def col (i : ℕ) := denominator D.p D.H (D.X.height i)
def band (i : ℕ) := level D.H (D.X.height i)
def mult := 1 + 10/(D.p:ℚ)
def L := block D.p D.H

theorem qbounds : 1 ≤ D.τ * D.q ∧ D.τ * D.q ≤ 2 := by
  have ht := D.lower
  have hl : D.τ⁻¹ ≤ (D.q:ℚ) := D.resolution ▸ Nat.le_ceil _
  have hu : (D.q:ℚ) < D.τ⁻¹ + 1 := D.resolution ▸ Nat.ceil_lt_add_one (by positivity)
  have he := mul_inv_cancel₀ ht.ne'
  constructor
  · exact he.ge.trans (mul_le_mul_of_nonneg_left hl ht.le)
  · linarith [mul_lt_mul_of_pos_left hu ht,D.upper]

theorem qpos : 0 < D.q := by
  rw [D.resolution]
  exact Nat.ceil_pos.mpr (inv_pos.mpr D.lower)

theorem large : 1000 ≤ D.q := by
  have ht := mul_le_mul_of_nonneg_right D.upper (Nat.cast_nonneg (α:=ℚ) D.q)
  exact_mod_cast (show (1000:ℚ) ≤ D.q by linarith [D.qbounds.1])

theorem pbig : 8 ≤ D.p := by unfold p; have := D.large;omega

theorem ppos : 0 < D.p := by have := D.pbig;omega

theorem pos (hi : i < D.n) : 0 < D.h i :=
  ((Code.zero _).lt (D.scaled i hi) D.positive).mpr (D.X.pos i)

theorem cap_le : D.cap ≤ D.s := by
  have ht : D.τ^18 ≤ 1 := pow_le_one₀ D.lower.le (by linarith [D.upper])
  have he : Code D.s 1 D.s := by simp [Code]
  exact (D.capCode.le he D.positive).mpr ht

theorem le_M (hi : i < D.n) : D.h i ≤ D.M := by
  have ht := D.lower
  have h₁ : D.τ^6 * (D.τ*D.q)^16 ≤ 1 := by
    refine (mul_le_mul (pow_le_pow_left₀ ht.le D.upper 6)
      (pow_le_pow_left₀ (by positivity) D.qbounds.2 16) (by positivity) (by positivity)).trans ?_
    norm_num
  have h₂ : D.X.height i * D.q^16 ≤ D.τ^18 := calc
    _ ≤ D.τ^40 * D.q^16 := mul_le_mul_of_nonneg_right (D.tiny i hi) (by positivity)
    _ = D.τ^18 * (D.τ^6 * (D.τ*D.q)^16) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h₁
  apply (Nat.le_div_iff_mul_le (pow_pos D.qpos 16)).mpr
  have hh := D.scaled _ hi
  have hc := D.capCode
  unfold Code at *
  rw [← Nat.cast_le (α:=ℚ),Nat.cast_mul,Nat.cast_pow,← hc,← hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem Mpos : 0 < D.M := (D.pos D.nonempty).trans_le (D.le_M D.nonempty)

theorem Mle : D.M ≤ D.s := (Nat.div_le_self _ _).trans D.cap_le

theorem Hcode : Code D.s D.H D.M := by
  have := D.positive
  unfold Code H
  field_simp

theorem Hpos : 0 < D.H := ((Code.zero _).lt D.Hcode D.positive).mp D.Mpos

theorem Lpos : 0 < D.L := by have := D.ppos;have := D.Hpos;unfold L block;positivity

theorem Hbound : D.H * D.q^16 ≤ D.τ^18 := by
  have hp : (0:ℚ) < D.s := by exact_mod_cast D.positive
  have he := D.Hcode
  have hc := D.capCode
  unfold Code at he hc
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← mul_assoc,he,hc]
  exact_mod_cast Nat.div_mul_le_self D.cap (D.q^16)

theorem room : D.mult*D.τ^18 + (2*D.p:ℚ)*slack D.p D.H 0 ≤ (1+D.τ)*D.τ^18 := by
  have ht := D.lower
  have hq : (0:ℚ) < D.q := by exact_mod_cast D.qpos
  have h₁ : 10 / (D.p:ℚ) ≤ D.τ/2 := by
    unfold p
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [D.qbounds.1]
  have h₂ : (2*(10:ℚ)^13 * 20^7) ≤ D.τ*D.q^9 := by
    calc
      _ ≤ (1000:ℚ)^8 := by norm_num
      _ ≤ (D.q:ℚ)^8 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast D.large) _
      _ ≤ D.τ*D.q^9 := by
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_right D.qbounds.1 (show (0:ℚ) ≤ D.q^8 by positivity)]
  have h₃ : (10:ℚ)^13*D.H*(D.p:ℚ)^7 ≤ (D.τ/2)*D.τ^18 := by
    calc
      _ = (2*(10:ℚ)^13 * 20^7) * (D.H * D.q^7/2) := by unfold p;push_cast;ring
      _ ≤ (D.τ*D.q^9)*(D.H*D.q^7/2) :=
        mul_le_mul_of_nonneg_right h₂ (by have := D.Hpos;positivity)
      _ = (D.τ/2)*(D.H * D.q^16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left D.Hbound (by positivity)
  unfold mult
  linarith [h₃,total_slack D.p D.Hpos.le,mul_le_mul_of_nonneg_right h₁
    (show (0:ℚ) ≤ D.τ^18 by positivity)]

theorem band_eq (hi : i < D.n) : (D.M/D.h i).log2 = D.band i := by
  rw [D.Hcode.div (D.scaled i hi) D.positive]
  rfl

theorem band_lt (hi : i < D.n) : D.band i < D.J := by
  rw [← D.band_eq hi]
  have h := Nat.div_pos (D.le_M hi) (D.pos hi)
  exact (Nat.log2_lt h.ne').mpr (((Nat.div_le_self _ _).trans D.Mle).trans_lt
    (Nat.lt_size_self _))

theorem col_eq (hi : i < D.n) : 2*D.p*D.M / (2^D.band i*D.h i) = D.col i := by
  have hb : Code D.s D.L (2*D.p*D.M) := by
    have := D.Hcode
    unfold Code L block at *
    push_cast
    rw [← this];ring
  have hc : Code D.s (2^D.band i*D.X.height i) (2^D.band i*D.h i) := by
    have := D.scaled _ hi
    unfold Code at *
    push_cast
    rw [← this];ring
  exact hb.div hc D.positive

theorem round (hi : i < D.n) :
    2*D.p ≤ D.col i ∧ D.col i < 4*D.p ∧
      Match D.p D.H (D.col i) (D.band i) (D.X.height i) :=
  round_spec D.ppos (D.X.pos i) (((D.scaled _ hi).le D.Hcode D.positive).mp (D.le_M hi))

end Data
end DSA.RAM.UnitHeap.Multi
