/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

/-!
# Choosing the dyadic order for the pointwise bound

The band index is available in unary. The chosen power of two and
all rational heights use binary encodings.
-/
namespace DSA.Box.Sharp

open DSA.Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def chooseOrder (k : ℕ) : ℕ := 2 ^ (1 + (k - (k+1).log2)/5)

def tallest (xs : List DSA.Machine.Row) : ℚ := (xs.map (fun x => x.2.2)).foldr max 0

theorem chooseOrder_time : ComputableInPolyTime chooseOrder encUnary encNat := by
  have hl := Boxing.log_time.comp (unary_to_binary.comp unary_succ)
  exact binary_pow' (const 2) (unary_add' (const 1) (unary_div' (unary_sub' id' hl) (const 5)))

theorem tallest_time : ComputableInPolyTime tallest (encList DSA.Machine.rowCode) encRat := by
  have hv := ComputableInPolyTime.map (id' (encIn := DSA.Machine.rowCode)).snd'.snd'
  have hm := rat_listMaxD.comp ((const 0).prod hv)
  apply hm.of_enc_eq
  intro xs
  have he (ys : List ℚ) (u : ℚ) : ys.foldr max 0 ≤ u ↔ ys.foldl max 0 ≤ u := by
    rw [fold_max_le]
    induction ys with
    | nil => simp
    | cons i ys ih =>
      rw [List.foldr_cons,max_le_iff,ih,List.forall_mem_cons]
      tauto
  unfold tallest
  exact congrArg encRat (le_antisymm ((he _ _).mpr le_rfl) ((he _ _).mp le_rfl))

end DSA.Box.Sharp
