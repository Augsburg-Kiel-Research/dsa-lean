/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountPadding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-!
# Computing the odd grid side and the sizes of all levels

The arity is found by scanning a linear interval with the exact
predicate used in the padding construction. The number of rounds is
fixed. Therefore every power of the input-dependent side used in the
construction has fixed exponent.
-/

namespace DSA.Hardness.Triples.ArityPadding
open Turing.MultiTapeTM ComputableInPolyTime

private theorem search (t M : ℕ) :
    (List.range (42*M+8)).findIdx (fun r => decide (eligible t M r)) = side t M := by
  have large : 21*M ≤ (42*M+7)^2*((42*M+7)^t+1) := by
    rw [sq]
    exact ((show 21*M ≤ 42*M+7 by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have bound : side t M ≤ 42*M+7 := side_min ⟨by omega,by omega,large⟩
  apply (List.findIdx_eq (by rw [List.length_range]; omega)).mpr
  constructor
  · rw [List.getElem_range,decide_eq_true_eq]
    exact side_spec t M
  · intro j hj
    rw [List.getElem_range,decide_eq_false_iff_not]
    exact fun h => (Nat.not_le_of_lt hj) (side_min h)

theorem poly_eligible (t : ℕ) :
    ComputableInPolyTime (fun z : ℕ × ℕ => decide (eligible t z.1 z.2))
      (encProd encUnary encUnary) encBool := by
  have M := fst encUnary encUnary
  have r := snd encUnary encUnary
  have odd := (unary_mod.comp (r.prod (const 2))).decide_eq' (const 1)
  have size := unary_mul' ((unary_pow 2).comp r) (unary_add' ((unary_pow t).comp r) (const 1))
  have large := unary_le.comp ((unary_mul' (const 21) M).prod size)
  simpa only [eligible,Bool.decide_and,Function.comp_def] using
    bool_and.comp ((unary_le.comp ((const 7).prod r)).prod (bool_and.comp (odd.prod large)))

@[fun_prop]
theorem poly_side (t : ℕ) : ComputableInPolyTime (side t) encUnary encUnary := by
  have len : ComputableInPolyTime (fun M => 42*M+8) encUnary encUnary :=
    unary_add' (unary_mul' (const 42) id') (const 8)
  have h := findIdxWithInput (pred := fun M r => decide (eligible t M r))
    (range.comp len) (poly_eligible t)
  simpa only [Function.comp_def,search] using h

@[fun_prop]
theorem poly_tree (t : ℕ) : ComputableInPolyTime (fun M => (side t M)^t) encUnary encUnary :=
  (unary_pow t).comp (poly_side t)

@[fun_prop]
theorem poly_extra (t : ℕ) : ComputableInPolyTime (extra t) encUnary encUnary :=
  unary_sub' (unary_mul' ((unary_pow 2).comp (poly_side t))
    (unary_add' (poly_tree t) (const 1))) (unary_mul' (const 21) id')

@[fun_prop]
theorem poly_rows (t : ℕ) : ComputableInPolyTime (rows t) encUnary encUnary :=
  unary_add' (unary_mul' (const 21) id') (poly_extra t)

@[fun_prop]
theorem poly_bits (t : ℕ) : ComputableInPolyTime (bits t) encUnary encUnary :=
  (unary_clog_const 2).comp (poly_rows t)

@[fun_prop]
theorem poly_peak (t : ℕ) : ComputableInPolyTime (peak t) encUnary encUnary :=
  unary_mul' (unary_mul' (const 4) (unary_mul' (const 2) ((unary_pow 2).comp (poly_side t))))
    (unary_mul' (unary_mul' (const 420) (poly_bits t)) (poly_tree t))

theorem poly_repeats (t : ℕ) (β : ℝ) (b : ℕ) :
    ComputableInPolyTime (fun _ : ℕ => repeats t β b) encUnary encUnary := const _

theorem poly_repeatedSize (t : ℕ) (β : ℝ) (b : ℕ) :
    ComputableInPolyTime (fun M => repeats t β b * M) encUnary encUnary :=
  unary_mul' (poly_repeats t β b) id'

end DSA.Hardness.Triples.ArityPadding
