/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinPathLayout
public import DSA.Hardness.WireTwinPathPoly
public import DSA.Hardness.WireTwinWeight
public import DSA.Hardness.WireTwinRoute
public import DSA.Hardness.WireTwinMake
public import DSA.Hardness.WirePlacedHalvesBasic
public import DSA.Hardness.WireSource

@[expose] public section

/-!
# Printing a bisected placement from the table of literals

The double cover determines the first copy of each routed pair.
For each firing key, the layout printer then writes both addresses
in half-units. The placement agrees with the order of the ordinary
bisection printer, including any repeated triples.
-/

namespace DSA.Hardness.Wire
open Tests Triples Triples.Basic Turing.MultiTapeTM ComputableInPolyTime

namespace Twin
variable {m q U : ℕ} {v W : Fin 3 → Fin m → Fin q} {f : Reports} {w : ℕ → ℕ}

theorem routes_of_cover (hq : q ≤ m) (hW : Lists v W) (hf : Code.Agrees v W f)
    (hw : ∀ i : Fin m, w i.val ≤ 2)
    (hc : ∀ g x, (∑ i : Fin m, if v g i = x then w i.val else 0) = 2) :
    ∃ p : Plan v W 2, Routes p finProdFinEquiv.symm (routeBack m q f w) := by
  obtain ⟨p,_,back⟩ := routeBack_spec hq hW hf hw hc
  refine ⟨p,fun g x => ?_⟩
  obtain ⟨i,rfl⟩ := (@finProdFinEquiv m 2).surjective x
  change routeBack m q f w g.val (finProdFinEquiv i).val =
    (finProdFinEquiv ((p.dest g).symm (finProdFinEquiv.symm (finProdFinEquiv i)))).val
  have num (j : Fin m × Fin 2) : (finProdFinEquiv j).val = 2*j.1.val+j.2.val := Nat.add_comm _ _
  rw [Equiv.symm_apply_apply,num,num]
  exact back _ _

theorem paired (hq : q ≤ m) (hW : Lists v W) (hf : Code.Agrees v W f)
    (hw : ∀ i : Fin m, w i.val ≤ 2)
    (hc : ∀ g x, (∑ i : Fin m, if v g i = x then w i.val else 0) = 2)
    (L : ℕ) (hm : 0 < m) (hu : 6 ≤ U) {t : ℕ → ℕ → List Pulse}
    (ht : Faithful (compile (program v W L) q U hm hu) t)
    {n : ℕ} (hn : n = (compile (program v W L) q U hm hu).last+1) :
    let C := compile (program v W L) q U hm hu
    let a := makeTwins n m t (bottom L U f (routeBack m q f w))
    a.map Prod.fst = halves (U+1) (make n m t) ∧
    ∃ lay : (C.tape.halfUnits (U+1)).Layout m (2*(4*U)),
      Prints (fun j => (job (C.tape.halfUnits (U+1)) j,lay.bottom j)) a := by
  obtain ⟨p,hp⟩ := routes_of_cover hq hW hf hw hc
  obtain ⟨lay,loc⟩ := layout p hf hp L hm hu
  subst n
  exact makeTwins_correct ht (fun i => (compile_bounds _ _ _ _ _ i).2) lay loc

end Twin

def twinSchedule (M : ℕ) (u : FormulaTable) :=
  joinHalvesBasic M (duration (steps M) (events M u))
    (makeTwins (steps M) (rows M) (events M u)
      (Twin.bottom (bits M) (210*bits M) (reports (extra M) u)
        (routeBack (rows M) (6*M+extra M) (reports (extra M) u) (weights (extra M) u))))

theorem twinSchedule_correct {M V : ℕ} {F : Formula M V} {u : FormulaTable}
    (h : Represents u F) (hM : 0 < M) :
    let c := 210*bits M+1
    let a := twinSchedule M u
    a.map Prod.fst = halves c (assemble M u) ∧
    ∃ y, ((output F hM).halfUnits c).Packed y (2*peak M) ∧
      Prints (fun j => (job ((output F hM).halfUnits c) j,y j)) a := by
  let C := (scale hM).tests (Triples.values (extra M) F) (witnesses (extra M) F)
  have f : Faithful C (events M u) := events_faithful h hM
  have n : steps M = C.last+1 := by
    unfold steps C Prefix.Scale.tests
    rw [compile_last]
    unfold rows
    rw [length_program]
    omega
  have w := h.weights (extra M)
  obtain ⟨right,lay,k⟩ := Twin.paired (w := weights (extra M) u) (f := reports (extra M) u)
    (by omega) (canonical_lists (extra M) F) (h.reports_eq (extra M)) w.1 w.2
    (bits M) (scale hM).rows_pos (scale hM).large f n
  obtain ⟨eq,y,pack,pr,_⟩ := joinHalvesBasic_correct h hM lay k right
  exact ⟨eq,y,pack,pr⟩

theorem poly_twinSchedule {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}
    (hm : ComputableInPolyTime M e encUnary) (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime (fun x => twinSchedule (M x) (u x)) e
      (encList (encProd encJob encUnary)) := by
  let t := fun z => events (M z) (u z)
  let f := fun z => reports (extra (M z)) (u z)
  let w := fun z => weights (extra (M z)) (u z)
  let back := fun z => routeBack (rows (M z)) (6*M z+extra (M z)) (f z) (w z)
  let b := fun z => Twin.bottom (bits (M z)) (210*bits (M z)) (f z) (back z)
  have hn := poly_steps.comp hm
  have ha := poly_events_of hm hu
  have hr := poly_rows.comp hm
  have he := poly_extra.comp hm
  have hL := poly_bits.comp hm
  have hU := unary_mul' (const 210) hL
  have hq := unary_add' (unary_mul' (const 6) hm) he
  have p := fst e encUnary
  have hf (g : ℕ) : ComputableInPolyTime (fun z : α × ℕ => f z.1 g z.2)
      (encProd e encUnary) Code.encPair :=
    poly_reports_of (he.comp p) (hu.comp p) (const g) (snd e encUnary)
  have hw : ComputableInPolyTime (fun z : α × ℕ => w z.1 z.2)
      (encProd e encUnary) encUnary :=
    poly_weights_of (he.comp p) (hu.comp p) (snd e encUnary)
  have hb := poly_routeBack (f := f) (w := w) hr hq hf hw
  have addr := Twin.poly_bottom_keys (f := f) (back := back) hL hU hf hb
  have tests := poly_makeTwins (t := t) (b := b) hn hr ha addr
  have time := poly_joinHalvesBasic hm (poly_duration (w := t) hn ha) tests
  simp only [Function.comp_def,t,b,back,f,w] at time
  exact time

end DSA.Hardness.Wire
