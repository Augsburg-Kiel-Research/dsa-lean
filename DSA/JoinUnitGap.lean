/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnitLower

@[expose] public section

/-!
# Polynomial grid size for the integer alternative

Integer estimates are applied at the fixed peak P/z. A uniform
upper bound on the number of steps suffices throughout, since
the peak is preserved by every intermediate operation.
-/
namespace DSA.Join.BatchPair
open Batch Finset Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} {A c m d : ℕ} (R : Queues X p κ)

def unitSteps (Q A : ℕ) := Q * maxUnits Q A
def unitDenom (Q A : ℕ) := 2*A*unitSteps Q A
def unitCells (c m d Q A : ℕ) :=
  4*A + (unitDenom Q A*(c*maxUnits Q A^m))^d

theorem z_le (p : Params) : z p ≤ p.W := by
  apply (div_le_self p.gp.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))).trans
  apply (mul_le_of_le_one_left p.up.le (by linarith [p.lim] : p.a ≤ 1)).trans
  have hh := p.qv (k := 1) p.queues
  simp only [Nat.cast_one,one_mul] at hh
  have hw := mul_le_of_le_one_left p.wp.le (by linarith [p.lim] : p.a ≤ 1)
  exact p.uv.trans (hh.trans (by linarith [p.wp]))

theorem whole_peak (hx : X.peak = 1) : (p.M:ℚ) ≤ (whole R).peak := by
  have hu : 1 ≤ (upper R).peak := hx ▸ expansion_peak (expand R)
  rw [whole,Instance.scale_peak,← div_eq_inv_mul,le_div_iff₀ (z_pos p)]
  have he : (p.M:ℚ)*p.W = 1 := by rw [Params.W,mul_one_div,div_self (Nat.cast_pos.mpr p.count).ne']
  exact (mul_le_mul_of_nonneg_left (z_le p) (Nat.cast_nonneg _)).trans (he.le.trans hu)

theorem unit_gap (law : Units.LocalLaw c m d) (hd : 0 < d) (hA : 1/p.a ≤ (A:ℚ))
    (hm : unitCells c m d p.Q A ≤ p.M)
    (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    opt (upper R) ≤ opt (lower R) + p.a := by
  let D := unitDenom p.Q A
  let P := unit_plan R hA hc hx
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.mul_pos (by decide) (precision_pos hA)) (Nat.mul_pos p.queues (max_units_pos hA)))
  have ht : ((D:ℝ)*(c*(maxUnits p.Q A:ℝ)^m))^d ≤ ((whole R).peak:ℝ) := by
    have hh : (D*(c*maxUnits p.Q A^m))^d ≤ p.M := (Nat.le_add_left _ _).trans hm
    exact (show ((D:ℝ)*(c*(maxUnits p.Q A:ℝ)^m))^d ≤ p.M by exact_mod_cast hh).trans
      (by exact_mod_cast whole_peak R hx)
  obtain ⟨_,hu⟩ := P.total (show initialUnits R ≤ initialUnits R from le_rfl) law hd hD ht
    (p.M1.trans (whole_peak R hx))
  have hs : ∑ r, initialUnits R r ≤ unitSteps p.Q A := by
    apply (sum_le_card_nsmul _ _ (maxUnits p.Q A) fun r _ => (P.bound r).le).trans
    rw [card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ R.bound
  have hk := Rat.cast_nonneg (K := ℝ) |>.mpr (whole R).peak_nonneg
  have hv := hu.trans (add_le_add (unit_lower R hA hc hx) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hs) (by positivity : 0 ≤ 1/(D:ℝ)*(whole R).peak)))
  rw [whole,integer,scaled_opt,scaled_opt,Instance.scale_peak,Rat.cast_mul] at hv
  have hp := Rat.cast_pos (K := ℝ) |>.mpr (inv_pos.mpr (z_pos p))
  have hw : opt (upper R) ≤ opt (lower R) + unitSteps p.Q A * (1/(D:ℝ)*(upper R).peak) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold lower
    unfold state at hv
    linarith
  apply hw.trans
  apply add_le_add_right
  have hb : ((upper R).peak:ℝ) ≤ 2 := by exact_mod_cast upper_le R hx.le
  have ha : 1 ≤ (A:ℝ)*p.a := by exact_mod_cast precision hA
  rw [one_div,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ hD]
  unfold D unitDenom
  push_cast
  have hq := Nat.cast_nonneg (α := ℝ) (unitSteps p.Q A)
  linarith [mul_le_mul_of_nonneg_right ha hq,mul_le_mul_of_nonneg_left hb hq]

theorem unit_reduction (law : Units.LocalLaw c m d) (hd : 0 < d) (hA : 1/p.a ≤ (A:ℚ))
    (hm : unitCells c m d p.Q A ≤ p.M)
    (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    opt (upper R) ≤ (1+11*(p.a:ℝ))*opt X := by
  have hh : 4*A ≤ p.M := (Nat.le_add_right _ _).trans hm
  have hu : 4/p.a ≤ (p.M:ℚ) := by
    rw [div_le_iff₀ p.pos]
    have hv : (4:ℚ)*A ≤ p.M := by exact_mod_cast hh
    linarith [precision hA,mul_le_mul_of_nonneg_right hv p.pos.le]
  exact finish R hc hx hu (unit_gap R law hd hA hm hc hx)

end DSA.Join.BatchPair
