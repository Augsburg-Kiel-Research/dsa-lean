/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFinal
public import DSA.Hardness.WireRandomizedNear

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


open Filter Asymptotics
open TimeTransfer (power)

/-!
# A linear exponent for every height cap

For k ≥ 6 use t = ⌊(k−6)/11⌋. Then the construction fits the
cap and k/11 is strictly less than t+2. The two machine models
use the same arithmetic and the same set of allowed queries.
-/
namespace Caps

def cap (k : ℕ) (H : Finset ℕ) := H.card ≤ k

theorem restrict {k t : ℕ} (ht : 11*t+6 ≤ k) {A : Set Query}
    (h : SeparatesOn (cap k) A) : SeparatesOn (few t) A :=
  fun x hx => h x ⟨hx.proper,hx.positive,hx.peak,Nat.le_trans hx.heights ht⟩

private theorem indices (k : ℕ) (hk : 6 ≤ k) :
    ∃ t : ℕ, 11*t+6 ≤ k ∧ (k:ℝ)/11 < ((t+2:ℕ):ℝ) := by
  refine ⟨(k-6)/11,by omega,?_⟩
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<11)).mpr
  exact_mod_cast (show k < ((k-6)/11 + 2)*11 by omega)

theorem deterministic (hyp : SH) (k : ℕ) (hk : 6 ≤ k) {u : ℕ → ℝ}
    (hu : u =O[atTop] power ((k:ℝ)/11)) : ¬ RestrictedBudget (cap k) u := by
  obtain ⟨_,sharp,_⟩ := sharp_of_sat
  obtain ⟨t,ht,lt⟩ := indices k hk
  rintro ⟨α,out,solve,⟨test,time,sep⟩,run⟩
  exact (sharp.arity t).power hyp (by positivity) lt hu
    ⟨α,out,solve,⟨test,time,restrict ht sep⟩,run⟩

theorem randomized (hyp : TimeTransfer.SH DSA.Hardness.Randomized.satTime)
    (k : ℕ) (hk : 6 ≤ k) {u : ℕ → ℝ} (hu : u =O[atTop] power ((k:ℝ)/11)) :
    ¬ Randomized.RestrictedBudget (cap k) u := by
  obtain ⟨_,src⟩ := near_source
  obtain ⟨t,ht,lt⟩ := indices k hk
  rintro ⟨α,out,solve,test,good,run,time,suc,sep⟩
  exact ((Randomized.sharp src).arity t).power hyp (by positivity) lt hu
    ⟨α,out,solve,test,good,run,time,suc,fun f hf => restrict ht (sep f hf)⟩

private theorem powers {a b : ℝ} (h : a ≤ b) : power a =O[atTop] power b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  simp only [one_mul,power,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) h

/-- All sufficiently large k are excluded, even if the machines
and polynomial overheads may depend on k. -/
theorem sublinear (g : ℕ → ℝ) (hg : g =o[atTop] (fun k : ℕ => (k : ℝ))) :
    ∀ᶠ k in atTop, ∀ u, u =O[atTop] power (g k) →
      (SH → ¬ RestrictedBudget (cap k) u) ∧
      (TimeTransfer.SH DSA.Hardness.Randomized.satTime →
        ¬ Randomized.RestrictedBudget (cap k) u) := by
  filter_upwards [eventually_ge_atTop (6:ℕ),hg.def (by norm_num : (0:ℝ) < 1/11)]
    with k hk h u hu
  simp only [Real.norm_eq_abs,Nat.abs_cast] at h
  have small : g k ≤ (k:ℝ)/11 := by linarith [le_abs_self (g k)]
  have clock := hu.trans (powers small)
  exact ⟨fun sh => deterministic sh k hk clock,fun sh => randomized sh k hk clock⟩

end Caps
end DSA.Hardness.Wire
