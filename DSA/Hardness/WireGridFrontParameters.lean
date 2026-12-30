/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridScalePadding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

/-!
# Computing the grid side, padding and dimensions

Search over a linearly bounded number of leaves. Rounding each trial
up to a power of three keeps both the depth and the tested power
polynomial in the input, including on unsuccessful trials.
-/

namespace DSA.Hardness.Triples.GridPadding
open Turing.MultiTapeTM ComputableInPolyTime

private def eligible (M k : ℕ) :=
  decide (21*M ≤ (Nat.clog 3 k)^2 * (3^(Nat.clog 3 k)+1))

private def search (M : ℕ) := (List.range (126*M+2)).findIdx (eligible M)

private theorem leaves_le (M : ℕ) : 3^side M < 126*M+2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hs : side 0 ≤ 0 := (side_le_iff _ _).mpr (by decide)
    rw [Nat.eq_zero_of_le_zero hs]
    decide
  · have h : 3^side M ≤ rows M := by
      rw [rows_eq]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := side_ge hM; omega)))
    exact (h.trans (row_bounds hM).2).trans_lt (by omega)

private theorem searched (M : ℕ) : Nat.clog 3 (search M) = side M := by
  have yes : eligible M (3^side M) = true := by
    rw [eligible, Nat.clog_pow 3 _ (by decide), decide_eq_true_eq]
    exact (side_le_iff _ _).mp le_rfl
  have lt : search M < (List.range (126*M+2)).length :=
    List.findIdx_lt_length_of_exists ⟨_,List.mem_range.mpr (leaves_le M),yes⟩
  have ok := (List.findIdx_eq (p := eligible M) lt).mp (rfl : search M = search M)
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    by_contra! h
    have no := ok.2 _ h
    rw [List.getElem_range,yes] at no
    contradiction
  · have witness := ok.1
    rw [List.getElem_range,eligible,decide_eq_true_eq] at witness
    exact (side_le_iff _ _).mpr witness

private theorem poly_eligible :
    ComputableInPolyTime (fun z : ℕ × ℕ => eligible z.1 z.2)
      (encProd encUnary encUnary) encBool := by
  have M := fst encUnary encUnary
  have k := snd encUnary encUnary
  have d := (unary_clog_const 3).comp k
  have size := unary_mul' ((unary_pow 2).comp d) (unary_add' (unary_pow_clog_const k 3 3) (const 1))
  exact unary_le' (unary_mul' (const 21) M) size

private theorem poly_search : ComputableInPolyTime search encUnary encUnary :=
  findIdxWithInput (pred := eligible)
    (range.comp (unary_add' (unary_mul' (const 126) id') (const 2))) poly_eligible

@[fun_prop]
theorem poly_side : ComputableInPolyTime side encUnary encUnary := by
  simpa only [Function.comp_def,searched] using (unary_clog_const 3).comp poly_search

@[fun_prop]
theorem poly_tree : ComputableInPolyTime (fun M => 3^side M) encUnary encUnary := by
  simpa only [searched] using unary_pow_clog_const poly_search 3 3

@[fun_prop]
theorem poly_extra : ComputableInPolyTime extra encUnary encUnary :=
  unary_sub' (unary_mul' ((unary_pow 2).comp poly_side)
    (unary_add' poly_tree (const 1))) (unary_mul' (const 21) id')

@[fun_prop]
theorem poly_rows : ComputableInPolyTime rows encUnary encUnary :=
  unary_add' (unary_mul' (const 21) id') poly_extra

@[fun_prop]
theorem poly_bits : ComputableInPolyTime bits encUnary encUnary :=
  (unary_clog_const 2).comp poly_rows

@[fun_prop]
theorem poly_smallPeak : ComputableInPolyTime smallPeak encUnary encUnary :=
  unary_mul' (unary_mul' (const 4) (unary_mul' (const 2) ((unary_pow 2).comp poly_side)))
    (unary_mul' (const 42) poly_tree)

@[fun_prop]
theorem poly_largePeak : ComputableInPolyTime largePeak encUnary encUnary :=
  unary_mul' (unary_mul' (const 4) (unary_mul' (const 2) ((unary_pow 2).comp poly_side)))
    (unary_mul' (unary_mul' (const 420) poly_bits) poly_tree)

end DSA.Hardness.Triples.GridPadding
