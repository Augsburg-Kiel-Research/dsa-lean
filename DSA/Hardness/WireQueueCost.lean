/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQueueLoop
public import DSA.Hardness.BitGeneralQP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic

@[expose] public section

namespace DSA.Hardness.Wire.QueueSearch
open Machine Turing.MultiTapeTM ComputableInPolyTime

open Asymptotics Filter

/-! A polynomial degree in the unary denominator yields a polynomial
exponent for the whole machine, including the loop over all trials. -/

variable {D : ℕ → ℕ} {f : Tape → Tape}

theorem growth (h : PolyBounded id D) :
    ∃ k : ℕ, (fun d => (D d : ℝ)) =O[atTop] TimeTransfer.power k := by
  obtain ⟨c,k,hc⟩ := h.exists_le
  refine ⟨k,IsBigO.of_bound ((c:ℝ)*2^k) ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  rw [TimeTransfer.power,Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  have he : D d ≤ c * 2^k * d^k := by
    rw [mul_assoc,← mul_pow]
    exact (hc d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp; omega) _))
  exact_mod_cast he

theorem limit_exp (hD : ComputableInPolyTime D encUnary encUnary)
    (time : Batch.Code.SingleCost (D ∘ param) f) :
    ∃ (u : ℕ → ℝ) (k : ℕ), Bit.Exp f encBits encBits (u ∘ param) ∧
      u =O[atTop] TimeTransfer.power k := by
  obtain ⟨A,b,c,hf⟩ := time
  let exponent := fun d => A * D d * ((D d).log2 + 1)
  have pd : PolyBounded id D := by
    change PolyBounded (fun n : ℕ => n) (fun n => D n)
    simpa only [encUnary_apply,List.length_replicate] using hD.polyBounded_length
  have pl : PolyBounded id (fun d => (D d).log2) := pd.mono fun d => Nat.log2_le_self _
  have pe : PolyBounded id exponent := ((PolyBounded.const A).mul pd).mul (pl.add (.const 1))
  obtain ⟨k,pg⟩ := growth pe
  refine ⟨fun d => (exponent d : ℝ),k,⟨b,c,_,_,?_,ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hf⟩,pg⟩
  intro w
  change ((Batch.Code.limit A b c (D (param w)) w.length : ℕ) : ℝ) ≤
    c * ((2 : ℝ) ^ (exponent (param w) : ℝ) * ((encBits w).length + 2 : ℝ)^b) + c
  rw [Real.rpow_natCast,encBits_apply]
  have h : Batch.Code.limit A b c (D (param w)) w.length ≤
      c * (2 ^ exponent (param w) * (w.length+2)^b) + c :=
    (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (2 ^ exponent (param w))
      (Nat.pow_le_pow_left (by omega : w.length+1 ≤ w.length+2) b))).trans (Nat.le_add_right _ _)
  exact_mod_cast h

end DSA.Hardness.Wire.QueueSearch
