/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinWitness
public import DSA.JoinCeilings

@[expose] public section

/-!
# Exact sweeps on the common grid

All exponent vectors below the initial state, including the two
endpoints, have the same polynomially bounded integer peak. The
search returns exact rational coordinates, also against arbitrary
real placements. Its placement trials are bounded uniformly.
-/
namespace DSA.Join.BatchPair
open Finset Batch Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} {A : ℕ} (R : Queues X p κ)

def z (p : Params) := p.g/2^depth p

theorem z_pos (p : Params) : 0 < z p := div_pos p.gp (by positivity)

def peakBound (Q M A : ℕ) := 256*(Q*M*A^2)^2*maxPieces Q A

theorem peak_budget (hA : 1/p.a ≤ (A:ℚ)) :
    2/z p ≤ (peakBound p.Q p.M A:ℚ) := by
  have hh : 2/p.g ≤ ↑(256*p.D^2 : ℕ) := by
    apply le_trans _ p.height
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [p.pos]) p.gp.le
  have hu : 2/p.g ≤ ↑(256*(p.Q*p.M*A^2)^2 : ℕ) :=
    hh.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limit_le hA) _)))
  rw [z,div_div_eq_mul_div,mul_comm (2:ℚ) _,mul_div_assoc,peakBound,Nat.cast_mul,mul_comm (↑(256*(p.Q*p.M*A^2)^2 : ℕ):ℚ)]
  exact mul_le_mul (by exact_mod_cast copies_le hA) hu
    (div_nonneg (by norm_num) p.gp.le) (Nat.cast_nonneg _)

def state (e : κ → ℕ) := refineBy (upper R) (tag R) e

def ticks (e : κ → ℕ) (i : Copy (tag R) e) :=
  units R.family.objects p.g i.1 * 2^(depth p - e (tag R i.1))

def integer (e : κ → ℕ) := (state R e).scale (z p)⁻¹ (inv_pos.mpr (z_pos p))

variable {e : κ → ℕ}

theorem integral_state (he : e ≤ initial R) : (integer R e).Integral (ticks R e) := by
  intro i
  have hn := (he (tag R i.1)).trans (initial_le R _)
  have heq : (2:ℚ)^depth p = 2^(depth p - e (tag R i.1))*2^e (tag R i.1) := by
    rw [← pow_add,Nat.sub_add_cancel hn]
  change (p.g/2^depth p)⁻¹ * (p.g * ↑(units R.family.objects p.g i.1) /
    2^e (tag R i.1)) = ↑(ticks R e i)
  have := p.gp
  rw [ticks,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,heq]
  field_simp

theorem integer_peak (e : κ → ℕ) :
    (integer R e).peak = (upper R).peak / z p := by
  rw [integer,Instance.scale_peak,state,← (grouping _ _ _).peak,div_eq_inv_mul]

theorem state_size (he : e ≤ initial R) (hA : 1/p.a ≤ (A:ℚ)) :
    Fintype.card (Copy (tag R) e) ≤ Fintype.card ι * maxPieces p.Q A := by
  rw [Fintype.card_sigma]
  apply le_trans _ (Nat.mul_le_mul_right _ (Fintype.card_le_of_surjective R.owner R.surjective))
  rw [← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by decide)
    ((he _).trans (initial_le R _))).trans (copies_le hA)

theorem integer_bound (hx : X.peak = 1) (hA : 1/p.a ≤ (A:ℚ)) (e : κ → ℕ) :
    ⌈(integer R e).peak⌉₊ ≤ peakBound p.Q p.M A := by
  rw [integer_peak]
  exact Nat.ceil_le.mpr ((div_le_div_of_nonneg_right
    (upper_le R hx.le) (z_pos p).le).trans (peak_budget hA))

theorem solve_state [DecidableEq κ] (he : e ≤ initial R)
    {ids : List (Copy (tag R) e)} (hn : ids.Nodup) (hc : ∀ i, i ∈ ids) :
    ∃ C x, (integer R e).exactSearch (ticks R e) ids = some (C,x) ∧
      (state R e).Fits (fun i => (↑(z p*x i : ℚ):ℝ)) (↑(z p*C : ℚ):ℝ) ∧
      opt (state R e) = (↑(z p*C : ℚ):ℝ) := by
  obtain ⟨C,x,hh,hx,hb⟩ := (integral_state R he).search hn hc
  have hy : (state R e).Fits (fun i => (↑(z p*x i : ℚ):ℝ)) (↑(z p*C : ℚ):ℝ) := by
    simpa [div_eq_mul_inv,mul_comm] using
      (state R e).unscale_fits (inv_pos.mpr (z_pos p)) hx
  refine ⟨C,x,hh,hy,le_antisymm (opt_le ⟨_,hy⟩) ?_⟩
  have hu := hb _ (opt_feasible (integer R e))
  rw [integer,scaled_opt,Rat.cast_inv,le_inv_mul_iff₀ (Rat.cast_pos.mpr (z_pos p))] at hu
  simpa using hu

theorem trial_bound [DecidableEq κ] (he : e ≤ initial R) (hx : X.peak = 1)
    (hA : 1/p.a ≤ (A:ℚ)) {ids : List (Copy (tag R) e)} (hn : ids.Nodup) :
    let K := ⌈(integer R e).peak⌉₊
    let B := peakBound p.Q p.M A
    (integer R e).allTrials (ticks R e) (K ^ 2) ids ≤
      (B ^ 2 + 1) * (ids.length * (B ^ 2 + 1) ^ B) := by
  apply ((integral_state R he).trials hn).trans
  have hu := integer_bound R hx hA e
  have hv := Nat.add_le_add_right (Nat.pow_le_pow_left hu 2) 1
  exact Nat.mul_le_mul hv (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hv _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hu)))

end DSA.Join.BatchPair
