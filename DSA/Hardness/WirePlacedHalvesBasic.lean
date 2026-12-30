/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePlacedHalvesTime
public import DSA.Hardness.WireAssemble
public import DSA.Hardness.BisectFormulaTwin

@[expose] public section

/-!
# Bisection certificates for the basic formula reduction

Given a placed list for the bisected tests, the printer adds the
canonical prefix and preserves the order of the ordinary job list.
The resulting half-unit addresses yield an optimal rational packing.
-/

namespace DSA.Hardness.Wire

theorem joinHalves_scale {m q ℓ L z K : ℕ} (p : Prefix.Scale m ℓ L z K)
    {v W : Fin 3 → Fin m → Fin q}
    {s : List Job} {r : List (Job × ℕ)} {u : List (Item × ℕ)} {front : List Item}
    (lay : ((p.tests v W).tape.halfUnits (210*L+1)).Layout m (2*(4*(210*L))))
    (h : Prints (fun j => (item p.front.P j,p.front.y j)) u)
    (k : Prints (fun j =>
      (job ((p.tests v W).tape.halfUnits (210*L+1)) j,lay.bottom j)) r)
    (left : u.map Prod.fst = front) (right : r.map Prod.fst = halves (210*L+1) s) :
    let a := joinHalves p.front.P.T (p.tests v W).tape.T u r
    a.map Prod.fst = halves (210*L+1) (join p.front.P.T (p.tests v W).tape.T front s) ∧
    ∃ y, ((p.reduction v W).halfUnits (210*L+1)).Packed y (2*K) ∧
      Prints (fun j => (job ((p.reduction v W).halfUnits (210*L+1)) j,y j)) a := by
  have fit : p.front.P.Packed p.front.y K :=
    Eq.mpr (congrArg (fun H => p.front.P.Packed p.front.y H) p.cap) p.spec.fits
  have grid : p.front.P.Grid (4*(210*L)) p.front.y := by
    rw [show 4*(210*L) = 7*(120*L) by omega]
    exact p.spec.grid
  exact joinHalves_certificate p.prefix_above p.uniform grid fit
    (by rw [p.peak]; ring) lay h k left right

open Triples Triples.Basic Tests

theorem joinHalvesBasic_correct {M V : ℕ} {F : Formula M V} {t : FormulaTable}
    (h : Represents t F) (hM : 0 < M) {r : List (Job × ℕ)}
    (lay : (((scale hM).tests (Triples.values (extra M) F) (witnesses (extra M) F)).tape.halfUnits
      (210*bits M+1)).Layout (rows M) (2*(4*(210*bits M))))
    (k : Prints (fun j => (job (((scale hM).tests (Triples.values (extra M) F)
      (witnesses (extra M) F)).tape.halfUnits (210*bits M+1)) j,lay.bottom j)) r)
    (right : r.map Prod.fst = halves (210*bits M+1) (make (steps M) (rows M) (events M t))) :
    let c := 210*bits M+1
    let a := joinHalvesBasic M (duration (steps M) (events M t)) r
    a.map Prod.fst = halves c (assemble M t) ∧
    ∃ y, ((output F hM).halfUnits c).Packed y (2*peak M) ∧
      Prints (fun j => (job ((output F hM).halfUnits c) j,y j)) a ∧
      ((output F hM).halve c).Optimal (fun j => (y j : ℝ)/2) (peak M) := by
  let C := (scale hM).tests (Triples.values (extra M) F) (witnesses (extra M) F)
  have f : Faithful C (events M t) := events_faithful h hM
  have n : steps M = C.last+1 := by
    unfold steps C Prefix.Scale.tests
    rw [compile_last]
    unfold rows
    rw [length_program]
    omega
  have dur : duration (steps M) (events M t) = C.tape.T := by
    rw [n]
    exact f.duration (scale hM).rows_pos
  obtain ⟨eq,y,pack,pr⟩ := joinHalves_scale (scale hM) lay (frontAdvice_basic hM) k
    (frontAdvice_map _ _ _) right
  dsimp only [joinHalvesBasic,assemble]
  rw [endSlot_eq hM,dur]
  exact ⟨eq,y,pack,pr,(output F hM).half_optimal _ (exact_peak F hM) pack⟩

end DSA.Hardness.Wire
