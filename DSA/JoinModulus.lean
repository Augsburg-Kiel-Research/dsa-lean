/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinWitness
public import DSA.JoinCeilings

@[expose] public section

/-!
# Polynomial choice of the cell count

Use a positive integer denominator d for the power saving.
The local inequality is written after taking the d-th power,
so only natural powers occur. The exponent m allows a polynomial
factor in both R and the queue count.
-/
namespace DSA.Join.BatchPair
open Batch Copies
open scoped Classical

def LocalLaw (c m d : ℕ) : Prop :=
  ∀ {ι τ κ : Type} [Fintype ι] [Fintype τ] [Fintype κ]
    {X : Instance ι} {Y : Instance τ} {f : ι → τ} {tag : τ → κ} {q : κ} {R : ℚ},
    Operation X Y f tag q R → 1 ≤ X.peak →
    ((opt Y-opt X)/X.peak)^d * X.peak ≤
      ((c:ℝ)*(Fintype.card κ*(R:ℝ))^m)^d

def coefficient (c m Q A : ℕ) := c*(Q*maxRatio Q A)^m
def denominator (Q A : ℕ) := 2*A*maxSteps Q A
def cells (c m d Q A : ℕ) :=
  4*A + 2*A*(denominator Q A*coefficient c m Q A)^d

variable {p : Params} {A c m d : ℕ}

theorem enough (hA : 1/p.a ≤ (A:ℚ)) (hm : cells c m d p.Q A ≤ p.M) :
    4/p.a ≤ (p.M:ℚ) ∧
    ((denominator p.Q A * coefficient c m p.Q A:ℕ):ℚ)^d ≤ 1/cutoff p := by
  let L := (denominator p.Q A * coefficient c m p.Q A : ℕ)^d
  have hh : (4:ℚ)*A + 2*A*L ≤ p.M := by exact_mod_cast hm
  have ha := p.pos
  have hp := precision hA
  have hL : 0 ≤ (L:ℚ) := by positivity
  constructor
  · rw [div_le_iff₀ ha]
    have hn : (4:ℚ)*A ≤ p.M := by linarith [show (0:ℚ) ≤ 2*A*L by positivity]
    linarith [mul_le_mul_of_nonneg_right hn ha.le]
  · rw [← Nat.cast_pow,min_peak]
    change (L:ℚ) ≤ _
    have hn : (2:ℚ)*A*L ≤ p.M := by linarith [show 0 ≤ (A:ℚ) by positivity]
    linarith [mul_le_mul_of_nonneg_right hn ha.le,mul_le_mul_of_nonneg_right hp hL]

theorem min_one (hm : 4/p.a ≤ (p.M:ℚ)) : 1 ≤ 1/cutoff p := by
  rw [min_peak]
  linarith [(div_le_iff₀ p.pos).mp hm]

theorem denom_pos (hA : 1/p.a ≤ (A:ℚ)) : 0 < denominator p.Q A :=
  Nat.mul_pos (Nat.mul_pos (by decide) (precision_pos hA))
    ((Nat.mul_pos p.queues (depth_pos p)).trans_le (steps_le hA))

theorem savings {x K D C : ℝ} (hd : 0 < d) (hp : 0 < D) (_hc : 0 ≤ C)
    (hk : 0 < K) (hn : (D*C)^d ≤ K) (h : x^d*K ≤ C^d) :
    x ≤ 1/D := by
  by_contra! hbad
  have he : 1 < x*D := (div_lt_iff₀ hp).mp hbad
  have hu : (x*D)^d*K ≤ K := by
    rw [mul_pow,mul_right_comm]
    apply (mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)).trans
    rwa [← mul_pow,mul_comm C]
  exact (not_le.mpr (lt_mul_of_one_lt_left hk (one_lt_pow₀ he hd.ne'))) hu

theorem relative {ι τ κ : Type} [Fintype ι] [Fintype τ] [Fintype κ]
    {X : Instance ι} {Y : Instance τ} {f : ι → τ} {tag : τ → κ} {q : κ}
    (law : LocalLaw c m d) (hd : 0 < d) (hA : 1/p.a ≤ (A:ℚ))
    (hm : cells c m d p.Q A ≤ p.M) (hb : Fintype.card κ ≤ p.Q)
    (op : Operation X Y f tag q (cutoff p/p.u)) (hk : 1/cutoff p ≤ X.peak) :
    opt Y-opt X ≤ 1/(denominator p.Q A:ℝ)*X.peak := by
  have hh := enough hA hm
  have hp := (min_one hh.1).trans hk
  have hk' : (0:ℝ) < X.peak := Rat.cast_pos.mpr (zero_lt_one.trans_le hp)
  have hc : (c:ℝ)*(Fintype.card κ*(↑(cutoff p/p.u):ℝ))^m ≤ coefficient c m p.Q A := by
    rw [coefficient,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hu := Rat.cast_pos (K := ℝ) |>.mpr (div_pos (cut_pos p) p.up)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (Nat.cast_le.mpr hb) (by exact_mod_cast ratio_le hA) hu.le (Nat.cast_nonneg _)) _
  apply (div_le_iff₀ hk').mp
  apply savings hd (Nat.cast_pos.mpr (denom_pos hA)) (Nat.cast_nonneg _) hk'
  · simpa using (Rat.cast_le (K := ℝ)).mpr (hh.2.trans hk)
  · apply (law op hp).trans
    have hu := Rat.cast_pos (K := ℝ) |>.mpr (div_pos (cut_pos p) p.up)
    exact pow_le_pow_left₀ (by positivity) hc _

end DSA.Join.BatchPair
