/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepPadding
public import DSA.PeakMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-!
# Reading the accuracy parameter on the original input

The decoder can return a default record for a malformed tape. Comparing
the re-encoded record with the input makes the computed parameter agree
with the cost definition on every tape.
-/

namespace DSA.Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def precisionOf (w : Tape) :=
  if dataCode (decoder.decode w) = w then Rounding.accuracy (decoder.decode w).1 else 1

theorem precision_eq (w : Tape) : precisionOf w = parameter w := by
  classical
  by_cases h : ∃ p, dataCode p = w
  · obtain ⟨p,rfl⟩ := h
    rw [precisionOf,decoder.decode_enc,parameter_data,ite_eq_left rfl]
  · have hn : dataCode (decoder.decode w) ≠ w := fun he => h ⟨_,he⟩
    simp [precisionOf,parameter,hn,h]

theorem accuracy_time : ComputableInPolyTime Rounding.accuracy encRat encNat := by
  have hh := intBin_toNat.comp (intBin_neg.comp (rat_floor.comp (rat_neg.comp rat_inv)))
  apply hh.of_enc_eq
  intro q
  simp only [Function.comp_apply,Rounding.accuracy,one_div,← Int.ceil_toNat]
  change encNat ⌈q⁻¹⌉.toNat = encNat (-⌊-q⁻¹⌋).toNat
  rw [Int.floor_neg,neg_neg]

theorem precision_time : ComputableInPolyTime precisionOf encBits encNat := by
  have h := decoder.computableInPolyTime
  have he : ComputableInPolyTime (fun w => dataCode (decoder.decode w)) encBits encBits :=
    h.of_enc_eq fun _ => rfl
  exact ite_decide (decide_eq' he id') (accuracy_time.comp ((fst _ _).comp h)) (const _)

theorem parameter_time : ComputableInPolyTime parameter encBits encNat :=
  precision_time.of_enc_eq (fun w => by rw [precision_eq])

/-- Removing the auxiliary padding costs at most another fixed change
of the exponents and constant of the uniform machine bound. -/
theorem parameter_padding {A : ℕ} (hA : 0 < A) {g : ℕ × Tape → Tape}
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    EPTASCost parameter (fun w => g (Padding.pad A (precisionOf w),w)) := by
  rw [funext precision_eq]
  exact Padding.generate hA parameter_time hg

end DSA.Machine
