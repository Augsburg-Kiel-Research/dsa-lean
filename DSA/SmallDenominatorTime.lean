/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallDenominator
public import DSA.BoxMachineUnit

@[expose] public section

/-!
# Polynomial time of the denominator search

The search enumerates q² pairs. Only q is given in unary. The block
index and every factor can use the ordinary binary representation.
-/
namespace DSA.Small
open DSA.Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev pairCode := encProd encNat encNat
abbrev tripleCode := encProd encNat pairCode
abbrev queryCode := encProd encUnary encNat
abbrev testCode := encProd queryCode pairCode

theorem interval_time : ComputableInPolyTime interval encUnary (encList encNat) :=
  mapWith binary_add unary_to_binary ((ComputableInPolyTime.map unary_to_binary).comp range)
    |>.of_enc_eq (by intro q; simp only [Function.comp_apply,interval,List.map_map]; rfl)

theorem options_time : ComputableInPolyTime options encUnary (encList pairCode) := by
  have hv : ComputableInPolyTime (fun p : ℕ × ℕ => (interval p.1).map fun d => (p.2,d))
      queryCode (encList pairCode) :=
    mapWith (id' (encIn := pairCode)) (snd _ _) (interval_time.comp (fst _ _))
  exact flatMapWith hv id' interval_time

theorem value_time : ComputableInPolyTime value pairCode encNat := binary_mul

theorem left_time : ComputableInPolyTime (fun p : ℕ × ℕ => p.2*p.1) queryCode encNat :=
  binary_mul' (snd _ _) (unary_to_binary.comp (fst _ _))

theorem top_time : ComputableInPolyTime (fun p : ℕ × ℕ => top p.1 p.2) queryCode encNat :=
  binary_sub' (binary_add' left_time (unary_to_binary.comp (fst _ _))) (const 1)

theorem factor_time : ComputableInPolyTime (fun p : (ℕ × ℕ) × Pair => factor p.1.1 p.1.2 p.2)
    testCode encNat :=
  binary_div.comp ((top_time.comp (fst _ _)).prod (value_time.comp (snd _ _)))

theorem possible_time : ComputableInPolyTime (fun p : (ℕ × ℕ) × Pair => possible p.1.1 p.1.2 p.2)
    testCode encBool :=
  binary_le' (left_time.comp (fst _ _)) (binary_mul' factor_time (value_time.comp (snd _ _)))

theorem pick_time : ComputableInPolyTime (fun p : ℕ × ℕ => pick p.1 p.2)
    queryCode pairCode :=
  listHeadDWithInput (filterWith possible_time id' (options_time.comp (fst _ _)))
    ((unary_to_binary.comp (fst _ _)).prod (const 1))

theorem select_time : ComputableInPolyTime (fun p : ℕ × ℕ => select p.1 p.2)
    queryCode tripleCode :=
  (factor_time.comp (id'.prod pick_time)).prod pick_time

theorem denominator_time : ComputableInPolyTime (fun p : ℕ × ℕ => denominator p.1 p.2)
    queryCode encNat :=
  binary_mul' select_time.fst' (value_time.comp select_time.snd')

end DSA.Small
