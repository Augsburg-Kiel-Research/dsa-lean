/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireUnitProgram
public import DSA.Hardness.WireFrontAdviceProgram
public import DSA.Hardness.WireSource
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime


open Triples Triples.Basic Tests

def splitPlaced (M c : ℕ) (u : FormulaTable) :=
  joinPlaced (endSlot M) (duration (steps M) (events M u)) c
    (frontAdvice (roots M) (depth M-start M) (unitHeight M))
    (assign (rows M) (4*(210*bits M))
      (pieces c (make (steps M) (rows M) (events M u))))

theorem splitPlaced_fst (M c : ℕ) (u : FormulaTable) :
    (splitPlaced M c u).map Prod.fst = pieces c (assemble M u) :=
  joinPlaced_fst _ _ _ (frontAdvice_map _ _ _) (assign_fst _ _ _)

theorem splitPlaced_scale {m q ℓ L z K c : ℕ} (p : Prefix.Scale m ℓ L z K)
    {v W : Fin 3 → Fin m → Fin q} (hw : Lists v W) (hc : 210*L+1 ≤ c)
    {s : List Job} {u : List (Item × ℕ)}
    (left : Prints (fun j => (item p.front.P j,p.front.y j)) u)
    (right : Prints (job (p.tests v W).tape) s) :
    let a := joinPlaced p.front.P.T (p.tests v W).tape.T c u
      (assign m (4*(210*L)) (pieces c s))
    ∃ y, ((p.reduction v W).splitAt c).Packed y K ∧
      Prints (fun j => (job ((p.reduction v W).splitAt c) j,y j)) a := by
  have peak : ((p.tests v W).tape.splitAt c).input.peak ≤ ((m*(4*(210*L)) : ℕ) : ℚ) := by
    rw [Prefix.split_peak]
    exact (p.test_peak hw).le
  obtain ⟨lay,pr⟩ := assign_correct (right.pieces c) (by have := p.pos; omega)
    (fun i => ite_eq_left (p.suffix_short hc i.1)) peak
  have eq : K = (2*m-1)*(4*(210*L)) := by rw [p.peak]; ring
  have front : p.front.P.Packed p.front.y ((2*m-1)*(4*(210*L))) := by
    rw [eq.symm.trans p.cap]
    exact p.spec.fits
  have grid : p.front.P.Grid (4*(210*L)) p.front.y := by
    rw [show 4*(210*L) = 7*(120*L) by omega]
    exact p.spec.grid
  have fit := lay.embed_grid p.uniform grid front
  rw [← eq] at fit
  exact ⟨_,p.front.P.split_splice _ _ fit,prints_joinPlaced left pr⟩

theorem splitPlaced_correct {M V c : ℕ} {F : Formula M V} {u : FormulaTable}
    (h : Represents u F) (hM : 0 < M) (hc : 210*bits M+1 ≤ c) :
    ∃ y, ((output F hM).splitAt c).Packed y (peak M) ∧
      Prints (fun j => (job ((output F hM).splitAt c) j,y j)) (splitPlaced M c u) := by
  let C := (scale hM).tests (Triples.values (extra M) F) (witnesses (extra M) F)
  have f : Faithful C (events M u) := events_faithful h hM
  have n : steps M = C.last+1 := by
    unfold steps C Prefix.Scale.tests
    rw [compile_last]
    unfold rows
    rw [length_program]
    omega
  rw [splitPlaced,n,endSlot_eq hM,f.duration (scale hM).rows_pos]
  exact splitPlaced_scale (scale hM) (canonical_lists _ F) hc (frontAdvice_basic hM) f.make

theorem poly_splitPlaced {α : Type} {e : α ↪ List Bool} {M c : α → ℕ} {u : α → FormulaTable}
    (hm : ComputableInPolyTime M e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun x => splitPlaced (M x) (c x) (u x)) e
      (encList (encProd encJob encUnary)) := by
  let w := fun x => events (M x) (u x)
  have ha := poly_events_of hm hu
  have hn := poly_steps.comp hm
  have width := unary_mul' (const 4) (unary_mul' (const 210) (poly_bits.comp hm))
  have arr := poly_make (w := w) hn (poly_rows.comp hm) ha
  have time := poly_joinPlaced (poly_endSlot.comp hm) (poly_duration (w := w) hn ha)
    hc (poly_frontAdvice_basic.comp hm) (poly_assign (poly_rows.comp hm) width (poly_pieces hc arr))
  simp only [Function.comp_def,w] at time
  exact time

end DSA.Hardness.Wire
