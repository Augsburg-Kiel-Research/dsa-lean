/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeFront
public import DSA.Hardness.FrontTimeStep
public import DSA.Hardness.WireTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial time for the fixed-depth odd-arity prefix

Arity and scale are unary inputs. The depth is fixed, so the program
is obtained by composing a fixed number of polynomial-time rounds.
-/

namespace DSA.Hardness.Arity
open Wire Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {r b t i : α → ℕ} {u k : α → Item}

namespace Emit

@[fun_prop]
theorem poly_iters (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => iters (r x)) e encUnary :=
  (unary_div_const 2).comp (unary_sub' hr (const 3))

@[fun_prop]
theorem poly_span (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => span (r x)) e encUnary := by
  polytime [span]

@[fun_prop]
theorem poly_extra (hr : ComputableInPolyTime r e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => extra (r x) (i x)) e encUnary :=
  (unary_lt' hi (poly_iters hr)).ite_decide (const 1) (const 0)

@[fun_prop]
theorem poly_entry (p : Spacing.Division.Kind) (hr : ComputableInPolyTime r e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => entry (r x) (i x) p) e encItem := by
  have stop := Front.poly_release p (unary_add' (poly_iters hr) (const 1)) hi
  have w : ComputableInPolyTime (fun x => weight (extra (r x) (i x)) p) e encUnary := by
    cases p <;> polytime [weight]
  polytime [entry]

@[fun_prop]
theorem poly_table (hr : ComputableInPolyTime r e encUnary) :
    ComputableInPolyTime (fun x => table (r x)) e (encList encItem) := by
  unfold table
  refine (listAppend encItem).comp (ComputableInPolyTime.prod ?_
    ((listAppend encItem).comp (ComputableInPolyTime.prod ?_ ?_)))
  · exact const _
  · polytime [due]
  · simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
    apply flatMapWithInput (range.comp (unary_add' (poly_iters hr) (const 1)))
    apply mapConst
    intro p _
    exact poly_entry p (hr.comp (fst _ _)) (snd _ _)

@[fun_prop]
theorem poly_old (hr : ComputableInPolyTime r e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hu : ComputableInPolyTime u e encItem) :
    ComputableInPolyTime (fun x => old (r x) (t x) (u x)) e encItem := by
  polytime [old]

@[fun_prop]
theorem poly_child (hr : ComputableInPolyTime r e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hu : ComputableInPolyTime u e encItem) (hk : ComputableInPolyTime k e encItem) :
    ComputableInPolyTime (fun x => child (r x) (t x) (b x) (u x) (k x)) e encItem := by
  polytime [child]

@[fun_prop]
theorem poly_round {l : α → List Item} (hr : ComputableInPolyTime r e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hl : ComputableInPolyTime l e (encList encItem)) :
    ComputableInPolyTime (fun x => round (r x) (t x) (b x) (l x)) e (encList encItem) := by
  have act : ComputableInPolyTime (fun x => (l x).filter (Front.active (t x)))
      e (encList encItem) := by
    apply filterWithInput hl
    polytime [Front.active]
  unfold round
  refine (listAppend encItem).comp (ComputableInPolyTime.prod ?_ ?_)
  · apply mapWithInput hl
    exact poly_old (hr.comp (fst _ _)) (ht.comp (fst _ _)) (snd _ _)
  · apply mapWithInput (poly_product act (poly_table hr))
    exact poly_child (hr.comp (fst _ _)) (ht.comp (fst _ _)) (hb.comp (fst _ _))
      (snd _ _).fst' (snd _ _).snd'

end Emit

@[fun_prop]
theorem poly_front_of (t : ℕ) (hr : ComputableInPolyTime r e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => front (r x) t (b x)) e (encList encItem) := by
  induction t generalizing b with
  | zero =>
    simp only [front]
    apply mapWithInput (poly_product (range.comp (unary_mul' (const 2) hr)) (range.comp hr))
    polytime
  | succ t ih =>
    simp only [front]
    exact Emit.poly_round hr (by polytime) hb (ih (unary_mul' hr hb))

theorem poly_front (t : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ => front x.1 t x.2)
      (encProd encUnary encUnary) (encList encItem) :=
  poly_front_of t (fst _ _) (snd _ _)

/-- An original red parent leaves at the first event, including at depth zero. -/
theorem parent_stop (R : Type) [Fintype R] (r : ℕ) (hr : 7 ≤ r ∧ r%2=1)
    (t : ℕ) {b : ℕ} (hb : 0 < b) (i : R) :
    (build R r hr t b hb).P.stop (parent R r hr t hb i).val = 1 := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih =>
    have h : 0 < r*b := Nat.mul_pos (by omega) hb
    change oldStop (build R r hr t (r*b) h).P r (parent R r hr t h i).val = 1
    rw [oldStop,base,parent_red R r hr t h i,ite_eq_left rfl,Nat.add_zero,ih h]
    split <;> first | rfl | exact Eq.symm (by assumption)

/-- Splicing a suffix only extends terminal blue pieces. -/
theorem middle_stop {I : Type} (r : ℕ) (hr : 7 ≤ r ∧ r%2=1) (t : ℕ)
    {b : ℕ} (hb : 0 < b) (S : Prefix I) (i : Grid.Block r) :
    (middle (Grid.Block r) r hr t b hb S).stop
      (middleParent (Grid.Block r) r hr t hb S i).val = 1 := by
  let P := (build (Grid.Block r) r hr t b hb).P
  let j := (parent (Grid.Block r) r hr t hb i).val
  have red : P.red j = true := parent_red _ r hr t hb i
  change (if P.Blue j then P.T+1+S.T+1 else P.stop j) = 1
  rw [ite_eq_right (show ¬ P.Blue j by simp [Prefix.Blue,red])]
  exact parent_stop _ r hr t hb i

/-- Plug a printed suffix into the printed odd-arity prefix. -/
theorem middle_spec {I : Type} {S : Prefix I} {s : List Job} (r : ℕ)
    (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) {b : ℕ} (hb : 0 < b) (hs : Prints (job S) s) :
    Prints (job (middle (Grid.Block r) r hr t b hb S))
      (Wire.join ((5*r-3)*t) S.T (front r t b) s) := by
  have h := prints_join (front_spec r hr t hb) hs
  rw [(specification (Grid.Block r) r hr t hb).time] at h
  exact h

theorem poly_middle (t : ℕ) {T : α → ℕ} {s : α → List Job}
    (hr : ComputableInPolyTime r e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hs : ComputableInPolyTime s e (encList encJob)) :
    ComputableInPolyTime (fun x =>
      Wire.join ((5*r x-3)*t) (T x) (front (r x) t (b x)) (s x)) e (encList encJob) :=
  poly_join (by polytime) hT (poly_front_of t hr hb) hs

end DSA.Hardness.Arity
