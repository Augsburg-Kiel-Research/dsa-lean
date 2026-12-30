/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FrontTimeBound
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Printing all ordinary rounds in polynomial time

The second unary input is a bound on the ternary expansion. For input
3^d the selected depth is exactly d.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace Front

theorem poly_budget :
    ComputableInPolyTime (fun x : Job =>
      budget x.1 (Nat.clog 3 x.2.1) (3^(Nat.clog 3 x.2.1)*x.2.2) (8^Nat.clog 3 x.2.1))
      encJob encUnary := by
  have n := (snd encUnary (encProd encUnary encUnary)).fst'
  have three := unary_pow_clog_const n 3 3
  have eight := unary_pow_clog_const n 8 3
  have d := (unary_clog_const 3).comp n
  polytime [budget]

theorem poly_run :
    ComputableInPolyTime (fun x : Job => run x.1 (Nat.clog 3 x.2.1) x.2.2) encJob tape := by
  have first := fst encUnary (encProd encUnary encUnary)
  have last := snd encUnary (encProd encUnary encUnary)
  have d := (unary_clog_const 3).comp last.fst'
  have u := unary_mul' (unary_pow_clog_const last.fst' 3 3) last.snd'
  exact ComputableInPolyTime.iterate d (poly_initial.comp (first.prod u)) poly_step
    (ComputableInPolyTime.polyBounded poly_budget) (fun x i hi => length_bound _ _ _ i hi)

end Front

theorem poly_front :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => front x.1 (Nat.clog 3 x.2.1) x.2.2)
      encJob (encList encItem) :=
  Front.poly_run.snd'.snd'

@[fun_prop]
theorem poly_front_of {α : Type} {e : α ↪ List Bool} {h d a : α → ℕ}
    (hh : ComputableInPolyTime h e encUnary)
    (hd : ComputableInPolyTime (fun x => 3^d x) e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => front (h x) (d x) (a x)) e (encList encItem) := by
  simpa only [Function.comp_def,Nat.clog_pow 3 _ (by decide : 1 < 3)] using
    poly_front.comp (hh.prod (hd.prod ha))

end DSA.Hardness.Wire
