/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireSource
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

open Triples Cslib.Complexity Cslib.Logic.PL

theorem poly_accuracy (C : ℕ) {N : CNF ℕ → ℕ} (hN : ComputableInPolyTime N encCNF encUnary) :
    ComputableInPolyTime (fun φ => C*Nat.clog 2 (N φ)) encCNF encUnary :=
  unary_mul' (const C) ((unary_clog_const 2).comp hN)

theorem reduce_using {f : CNF ℕ → CNF ℕ} {d m : CNF ℕ → ℕ}
    {k : ℕ → ℕ} {l : CNF ℕ → List Job}
    (hf : ComputableInPolyTime f encCNF encCNF) (hd : ComputableInPolyTime d encCNF encUnary)
    (hm : ComputableInPolyTime m encCNF encUnary) (hk : ComputableInPolyTime k encUnary encUnary)
    (hl : ComputableInPolyTime l encCNF (encList encJob)) :
    ComputableInPolyTime (fun φ => (d φ,k (m (f φ)),l (f φ))) encCNF encQuery :=
  poly_combine hd (hk.comp (hm.comp hf)) (hl.comp hf)

theorem poly_reduce {f : CNF ℕ → CNF ℕ} (C : ℕ) (hf : ComputableInPolyTime f encCNF encCNF) :
    ComputableInPolyTime (reduce f C) encCNF encQuery :=
  reduce_using hf (poly_accuracy C poly_inputSize) ClauseInput.poly_count poly_peak poly_schedule

end DSA.Hardness.Wire
