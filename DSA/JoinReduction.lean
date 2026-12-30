/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinModulus
public import DSA.JoinTwoSweeps

@[expose] public section

/-!
# Reduction to a single queue of identical pairs

The local estimate is a hypothesis throughout. In particular
none of the unconditional upper or lower estimates depend on
it. This step uses the exact optimum of the upper sweep only.
-/
namespace DSA.Join.BatchPair
open Batch Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} {A c m d : ℕ} (R : Queues X p κ)

theorem gap (law : LocalLaw c m d) (hd : 0 < d) (hA : 1/p.a ≤ (A:ℚ))
    (hm : cells c m d p.Q A ≤ p.M)
    (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    opt (upper R) ≤ opt (lower R) + p.a := by
  have hp := plan R hc hx
  have hD : 0 < (denominator p.Q A:ℝ) := Nat.cast_pos.mpr (denom_pos hA)
  have he (e g i) (hl : e ≤ initial R) (hs : Next (upper R) (tag R) e g i) :=
    relative law hd hA hm R.bound (hp.operation hl hs) (hp.peak_range hl hs).1
  apply (hp.total (one_div_pos.mpr hD).le ((steps R).trans (steps_le hA)) he).trans
  apply add_le_add_right
  rw [one_div,← div_eq_inv_mul,← mul_div_assoc]
  have hu : ((upper R).peak:ℝ) ≤ 2 := by exact_mod_cast hp.high
  have ht : 1 ≤ (A:ℝ)*p.a := by exact_mod_cast precision hA
  apply (div_le_iff₀ hD).mpr
  rw [denominator,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hq := Nat.cast_nonneg (α := ℝ) (maxSteps p.Q A)
  linarith [mul_le_mul_of_nonneg_right ht hq,mul_le_mul_of_nonneg_left hu hq]

theorem finish (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) (hm : 4/p.a ≤ (p.M:ℚ))
    (h : opt (upper R) ≤ opt (lower R) + p.a) :
    opt (upper R) ≤ (1+11*(p.a:ℝ))*opt X := by
  have hh : 1 ≤ opt X := by simpa [hx] using peak_le_opt X
  linarith [bounded R hc hx hm,mul_le_mul_of_nonneg_left hh (Rat.cast_nonneg.mpr p.pos.le)]

theorem reduction (law : LocalLaw c m d) (hd : 0 < d) (hA : 1/p.a ≤ (A:ℚ))
    (hm : cells c m d p.Q A ≤ p.M)
    (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    opt (upper R) ≤ (1+11*(p.a:ℝ))*opt X :=
  finish R hc hx (enough hA hm).1 (gap R law hd hA hm hc hx)

end DSA.Join.BatchPair
