/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeFormula
public import DSA.Hardness.ArityTimeFrontProgram
public import DSA.Hardness.ArityTimeParameters
public import DSA.Hardness.ArityTimeTables
public import DSA.Hardness.FixedTimeArrayProgram
public import DSA.Hardness.ReportTime
public import DSA.Hardness.WirePlanTime

@[expose] public section

/-!
# Printing the fixed-depth instance from a CNF

The repeated table drives the tests at all three coordinates. The
number of padded rows determines the time of the last test. Together
with the depth and the side this fixes every column departure.
-/

namespace DSA.Hardness.Wire
open Triples Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

namespace Array

def arity (t r a b T : ℕ) (l : List Job) : List Job :=
  let d := (5*r-3)*t
  border r a (d+1+T) (core r a (Wire.join d T (Arity.front r t b) l))

theorem arity_ok {I : Type} {S : Prefix I} {l : List Job} {r a b t : ℕ}
    (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) (hb : 0 < b) (he : 21*b*r^t = 2*a)
    (hs : Prints (job S) l) :
    Prints (job (Grid.tape (by omega : 0 < r) ha (Arity.data hr hb he S)))
      (arity t r a b S.T l) := by
  let P := Arity.data hr hb he S
  have middle := Arity.middle_spec r hr t hb hs
  have h := border_ok (by omega : 0 < r) ha P
    (core_ok P middle (Arity.middle_stop r hr t hb S))
  have time : (Arity.middle (Grid.Block r) r hr t b hb S).T = (5*r-3)*t+1+S.T := by
    change (Arity.build (Grid.Block r) r hr t b hb).P.T+1+S.T = _
    rw [(Arity.specification _ r hr t hb).time]
  rw [time] at h
  exact h

theorem poly_arity {α : Type} {e : α ↪ List Bool} (t : ℕ) {r a b T : α → ℕ}
    {l : α → List Job} (hr : ComputableInPolyTime r e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hT : ComputableInPolyTime T e encUnary) (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => arity t (r x) (a x) (b x) (T x) (l x)) e (encList encJob) := by
  have hd := unary_mul' (unary_sub' (unary_mul' (const 5) hr) (const 3)) (const t)
  have h := poly_border hr ha (unary_add' (unary_add' hd (const 1)) hT)
    (poly_core hr ha (Arity.poly_middle t hr hb hT hl))
  exact h

end Array

namespace Odd
open ArityPadding (side rows bits extra scale)

def events (t M : ℕ) (u : FormulaTable) :=
  Code.plan (bits t M) (rows t M) (6*M+extra t M) (210*bits t M) (reports (extra t M) u)

def assemble (t M : ℕ) (u : FormulaTable) : List Job :=
  let r := side t M
  let L := bits t M
  let m := rows t M
  Array.arity t r (420*L*r^t) (40*L) (56*L*m+15)
    (make (56*L+12) m (events t M u))

theorem assemble_correct (t : ℕ) {M V : ℕ} {u : FormulaTable} {F : Formula M V}
    (h : Represents u F) :
    Prints (job (ArityPadding.output t F)) (assemble t M u) := by
  let s := scale t M
  let v := Triples.values (extra t M) F
  let W := witnesses (extra t M) F
  have e : Prints (job (s.tests v W))
      (make (56*bits t M+12) (rows t M) (events t M u)) :=
    Code.emitted v W (reports (extra t M) u) (h.reports_eq (extra t M)) s.rows_pos s.unit_ge
  have time : (s.tests v W).T = 56*bits t M*rows t M+15 :=
    Nat.succ.inj (Tests.program_slots v W (bits t M) _ s.rows_pos s.unit_ge)
  have result := Array.arity_ok s.hr s.array_pos s.unit_pos s.size_eq e
  rw [time] at result
  exact result

variable {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}

theorem poly_events (t : ℕ) (hc : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime
      (fun z : α × ℕ × ℕ => events t (M z.1) (u z.1) z.2.1 z.2.2)
      (encProd e Code.encPair) encLine := by
  have hL := (ArityPadding.poly_bits t).comp hc
  have he := (ArityPadding.poly_extra t).comp hc
  have hq := unary_add' (unary_mul' (const 6) hc) he
  have hf (g : ℕ) : ComputableInPolyTime
      (fun z : α × ℕ => reports (extra t (M z.1)) (u z.1) g z.2)
      (encProd e encUnary) Code.encPair :=
    poly_reports_of (he.comp (fst e encUnary)) (hu.comp (fst e encUnary))
      (const g) (snd e encUnary)
  have h := Code.poly_plan (f := fun z => reports (extra t (M z)) (u z))
    hL ((ArityPadding.poly_rows t).comp hc) hq (unary_mul' (const 210) hL) hf
  simp only [Function.comp_def] at h
  exact h

theorem poly_assemble (t : ℕ) (hc : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun x => assemble t (M x) (u x)) e (encList encJob) := by
  have hr := (ArityPadding.poly_side t).comp hc
  have hL := (ArityPadding.poly_bits t).comp hc
  have hm := (ArityPadding.poly_rows t).comp hc
  have ha := unary_mul' (unary_mul' (const 420) hL) ((ArityPadding.poly_tree t).comp hc)
  have hb := unary_mul' (const 40) hL
  have c := unary_mul' (const 56) hL
  have hT := unary_add' (unary_mul' c hm) (const 15)
  have hl := poly_make (w := fun x => events t (M x) (u x))
    (unary_add' c (const 12)) hm (poly_events t hc hu)
  have h := Array.poly_arity t hr ha hb hT hl
  simp only [Function.comp_def] at h
  exact h

end Odd

def aritySchedule (t n : ℕ) (φ : CNF ℕ) : List Job :=
  Odd.assemble t (n*ClauseInput.count φ) (repeatedSource n φ)

theorem aritySchedule_correct (t n : ℕ) (φ : CNF ℕ) :
    Prints (job (ArityPadding.output t ((ClauseInput.source φ).replicate n)))
      (aritySchedule t n φ) :=
  Odd.assemble_correct t (repeatedSource_represents n φ)

theorem poly_aritySchedule (t n : ℕ) :
    ComputableInPolyTime (aritySchedule t n) encCNF (encList encJob) :=
  Odd.poly_assemble t (poly_repeatedCount n) (poly_repeatedSource n)

end DSA.Hardness.Wire
