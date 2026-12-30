/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFrontAdviceBound
public import DSA.Hardness.WireParameters
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial time for the annotated prefix

The second unary argument bounds the ternary expansion, so one can
perform the logarithmic number of rounds even on arbitrary inputs.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace Front.Placed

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

end Front.Placed

theorem poly_frontAdvice :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => frontAdvice x.1 (Nat.clog 3 x.2.1) x.2.2)
      encJob (encList (encProd encItem encUnary)) :=
  Front.Placed.poly_run.snd'.snd'

@[fun_prop]
theorem poly_frontAdvice_of {α : Type} {e : α ↪ List Bool} {h d a : α → ℕ}
    (hh : ComputableInPolyTime h e encUnary)
    (hd : ComputableInPolyTime (fun x => 3^d x) e encUnary)
    (ha : ComputableInPolyTime a e encUnary) :
    ComputableInPolyTime (fun x => frontAdvice (h x) (d x) (a x))
      e (encList (encProd encItem encUnary)) := by
  simpa only [Function.comp_def,Nat.clog_pow 3 _ (by decide : 1 < 3)] using
    poly_frontAdvice.comp (hh.prod (hd.prod ha))

open Triples.Basic

theorem frontAdvice_basic {M : ℕ} (hM : 0 < M) :
    Prints (fun j => (item (scale hM).front.P j,(scale hM).front.y j))
      (frontAdvice (roots M) (depth M-start M) (unitHeight M)) :=
  frontAdvice_spec _ _ (Nat.mul_pos (by decide : 0 < 120) (scale hM).pos)

theorem poly_frontAdvice_basic :
    ComputableInPolyTime (fun M => frontAdvice (roots M) (depth M-start M) (unitHeight M))
      encUnary (encList (encProd encItem encUnary)) := by
  have tree : ComputableInPolyTime (fun M => 3^(depth M-start M)) encUnary encUnary := by
    have eq : (fun M => 3^(depth M-start M)) =
        fun M => if M = 0 then 3^(depth 0-start 0) else leaves M := by
      funext M
      split
      · next h => rw [h]
      · next h => exact (leaves_eq (Nat.pos_of_ne_zero h)).symm
    rw [eq]
    polytime
  exact poly_frontAdvice_of poly_roots tree poly_unitHeight

end DSA.Hardness.Wire
