/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SixArithmetic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-!
# Unary parameters of the three- and six-height grids

A bounded scan computes the common side from its defining inequality.
Each repetition factor depends only on the fixed source promise.
-/

namespace DSA.Hardness.Triples.ThreePadding
open Turing.MultiTapeTM ComputableInPolyTime

private theorem search (M : ℕ) :
    (List.range (21*M+1)).findIdx (fun u => decide (21*M ≤ 2*u^2)) = side M := by
  have bound : side M ≤ 21*M := by
    apply (side_le_iff M _).mpr
    by_cases h : M = 0
    · simp [h]
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 21*M)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  apply (List.findIdx_eq (by rw [List.length_range]; omega)).mpr
  constructor
  · rw [List.getElem_range,decide_eq_true_eq]
    exact (side_le_iff M _).mp le_rfl
  · intro j hj
    rw [List.getElem_range,decide_eq_false_iff_not]
    exact fun h => (Nat.not_le_of_lt hj) ((side_le_iff M _).mpr h)

@[fun_prop]
theorem poly_side : ComputableInPolyTime side encUnary encUnary := by
  have len : ComputableInPolyTime (fun M => 21*M+1) encUnary encUnary :=
    unary_add' (unary_mul' (const 21) id') (const 1)
  have size := unary_mul' (const 21) (fst encUnary encUnary)
  have slots := unary_mul' (const 2) ((unary_pow 2).comp (snd encUnary encUnary))
  have h := findIdxWithInput (pred := fun M u => decide (21*M ≤ 2*u^2))
    (range.comp len) (unary_le.comp (size.prod slots))
  simpa only [Function.comp_def,search] using h

@[fun_prop]
theorem poly_extra : ComputableInPolyTime extra encUnary encUnary :=
  unary_sub' (unary_mul' (const 2) ((unary_pow 2).comp poly_side)) (unary_mul' (const 21) id')

@[fun_prop]
theorem poly_rows : ComputableInPolyTime rows encUnary encUnary :=
  unary_add' (unary_mul' (const 21) id') poly_extra

@[fun_prop]
theorem poly_bits : ComputableInPolyTime bits encUnary encUnary :=
  (unary_clog_const 2).comp poly_rows

@[fun_prop]
theorem poly_peak : ComputableInPolyTime peak encUnary encUnary :=
  unary_mul' (const 32) poly_rows

@[fun_prop]
theorem poly_sixPeak : ComputableInPolyTime sixPeak encUnary encUnary :=
  unary_mul' (const 48) poly_rows

theorem poly_repeats (β : ℝ) (b : ℕ) :
    ComputableInPolyTime (fun _ : ℕ => repeats β b) encUnary encUnary := const _

theorem poly_sixRepeat (β : ℝ) (b : ℕ) :
    ComputableInPolyTime (fun _ : ℕ => sixRepeat β b) encUnary encUnary := const _

theorem poly_repeatedSize (β : ℝ) (b : ℕ) :
    ComputableInPolyTime (fun M => repeats β b * M) encUnary encUnary :=
  unary_mul' (poly_repeats β b) id'

theorem poly_sixRepeatedSize (β : ℝ) (b : ℕ) :
    ComputableInPolyTime (fun M => sixRepeat β b * M) encUnary encUnary :=
  unary_mul' (poly_sixRepeat β b) id'

end DSA.Hardness.Triples.ThreePadding
