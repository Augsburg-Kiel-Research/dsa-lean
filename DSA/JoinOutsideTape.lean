/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutsideProgram

@[expose] public section

/-!
# Polynomial time at one common slot with arbitrary outside heights

The bounded-order branch uses the pointwise machine to build
boxes, packs them together with the untouched central requests
and expands each assigned address by its local offset.
-/

namespace DSA.Join.Pivot.Outside
open Machine Sparse
open Machine.Boxing (Item itemCode boxesCode)
open Machine.Boxing.Layers (Cells)
open Box.Fine (excess)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev listCode := encList itemCode
abbrev inputCode := encProd encRat (encProd encUnary (encProd encRat
  (encProd encRat (encProd encRat listCode))))

theorem outside_time :
    ComputableInPolyTime (fun p : ℚ × List Item => outside p.1 p.2)
      (encProd encRat listCode) listCode :=
  filterWith (bool_not.comp active_time) (fst _ _) (snd _ _)

theorem high_time : ComputableInPolyTime high listCode encRat :=
  rat_listMaxD.comp ((const 0).prod
    (ComputableInPolyTime.map (id' (encIn := itemCode)).fst'.snd'.snd'))

theorem simple_time : ComputableInPolyTime simple listCode outputCode := by
  have hi := fst itemCode itemCode
  have hh := unary_lt' (snd itemCode itemCode).snd' hi.snd'
  have hu := snd listCode itemCode
  have hf := filterWith hh hu (fst _ _)
  have he := (ComputableInPolyTime.map (id' (encIn := itemCode)).fst'.snd'.snd').comp hf
  exact mapWith (rat_sum.comp he) id' id'

theorem fixed_time : ComputableInPolyTime fixed itemCode itemCode := by
  have hi := id' (encIn := itemCode)
  exact hi.fst'.prod (unary_mul' (const 2) hi.snd')

theorem raised_time :
    ComputableInPolyTime (fun p : ℚ × Item => raised p.1 p.2)
      (encProd encRat itemCode) itemCode := by
  have hi := snd encRat itemCode
  have ht := hi.fst'.fst'.prod (hi.fst'.snd'.fst'.prod (fst _ _))
  exact ht.prod (unary_succ.comp (unary_mul' (const 2) hi.snd'))

abbrev objectsCode := encProd encRat (encProd listCode boxesCode)

theorem objects_time :
    ComputableInPolyTime (fun p : ℚ × List Item × Cells => objects p.1 p.2.1 p.2.2)
      objectsCode listCode := by
  have hp := id' (encIn := objectsCode)
  have hd := (ComputableInPolyTime.map fixed_time).comp hp.snd'.fst'
  have hs := mapWith raised_time hp.fst' (Boxing.Layers.labels_time.comp hp.snd'.snd')
  exact (listAppend itemCode).comp (hd.prod hs)

abbrev parentCode := encProd encRat (encProd encRat (encProd boxesCode itemCode))

theorem parent_time :
    ComputableInPolyTime (fun p : ℚ × ℚ × Cells × Item => parent p.1 p.2.1 p.2.2.1 p.2.2.2)
      parentCode itemCode := by
  have hp := id' (encIn := parentCode)
  have hs := hp.snd'.snd'
  have hi := hs.snd'
  have hh := Boxing.Layers.owner_time.comp hs
  have hl := Boxing.Layers.label_time.comp (hs.fst'.prod hh)
  exact ComputableInPolyTime.ite (active_time.comp (hp.fst'.prod hi)) (fixed_time.comp hi)
    (raised_time.comp (hp.snd'.fst'.prod hl))

theorem table_time : ComputableInPolyTime (fun p : Input × Cells => table p.1 p.2)
    (encProd inputCode boxesCode) tableCode := by
  have hp := fst inputCode boxesCode
  have ht := hp.snd'.snd'.snd'
  have hb := Boxing.Fine.height_time.comp (hp.snd'.fst'.prod hp.snd'.snd'.fst')
  have hd := filterWith active_time hp.fst' ht.snd'.snd'
  have hy := objects_time.comp (hb.prod (hd.prod (snd _ _)))
  have hz := standard_time.comp (hp.fst'.prod (ht.fst'.prod (hb.prod (hb.prod
    (ht.snd'.fst'.prod hy)))))
  exact ((zip itemCode encRat).comp (hy.prod hz)).of_enc_eq (fun _ => rfl)

theorem atItem_time : ComputableInPolyTime (fun p : Input × Item => atItem p.1 p.2)
    (encProd inputCode itemCode) encRat := by
  have hp := fst inputCode itemCode
  have hi := snd inputCode itemCode
  have hq := hp.snd'.fst'.prod hp.snd'.snd'.fst'
  have hb := Boxing.Fine.height_time.comp hq
  have hx := outside_time.comp (hp.fst'.prod hp.snd'.snd'.snd'.snd'.snd')
  have hr := Boxing.Fine.combined_time.comp (hq.prod (hi.prod hx))
  have hs := table_time.comp (hp.prod hr.fst')
  have hf := parent_time.comp (hp.fst'.prod (hb.prod (hr.fst'.prod hi)))
  exact (rat_add' (Sparse.read_time.comp (hs.prod hf)) hr.snd').of_enc_eq (fun _ => rfl)

theorem boxes_time : ComputableInPolyTime boxes inputCode outputCode :=
  mapWith atItem_time id' (id' (encIn := inputCode)).snd'.snd'.snd'.snd'.snd'

theorem select_time : ComputableInPolyTime select inputCode outputCode := by
  have hp := id' (encIn := inputCode)
  have hx := hp.snd'.snd'.snd'.snd'.snd'
  have hn := rat_natCast.comp (unary_to_binary.comp ((length itemCode).comp hx))
  have hs := rat_mul' hn hp.snd'.snd'.fst'
  exact ite_decide (rat_le' hs hp.snd'.snd'.snd'.fst') (simple_time.comp hx) boxes_time

theorem parameters_time : ComputableInPolyTime parameters Machine.dataCode inputCode := by
  have hp := id' (encIn := Machine.dataCode)
  have hx := (zipIdx rowCode).comp hp.snd'
  have hh := high_time.comp (outside_time.comp (hp.fst'.prod hx))
  have hl := peak_time.comp hp.snd'
  have hk := Boxing.level_time.comp (hl.prod hh)
  have hq := Boxing.Fine.chooseOrder_time.comp hk
  have hb := binary_min_unary' ((length rowCode).comp hp.snd') hq
  have hw := rat_div' (rat_mul' (const (10^27)) hl) (rat_pow' (rat_natCast.comp hq) (const 3))
  have hu := rat_add' hl (rat_mul' (const 10) hw)
  exact (hp.fst'.prod (hb.prod (hh.prod (hw.prod (hu.prod hx))))).of_enc_eq (fun _ => rfl)

theorem run_time : ComputableInPolyTime run Machine.dataCode outputCode :=
  select_time.comp parameters_time

/-- Theorem outside, including the case of no outside requests. -/
theorem outside_tape :
    ComputableInPolyTime run Machine.dataCode outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) (t : ℚ),
      let h := high (outside t (items X))
      (∀ a, h ≤ a ↔ 0 ≤ a ∧ ∀ i, ¬X.Active i t → X.height i ≤ a) ∧
      ∃ E : ℚ, 0 ≤ E ∧ packed X (X.peak+E) (run (t,rows X)) ∧
        E^11 ≤ (10^28)^11 * h^3 * (Box.Algorithm.level X.peak h + 1)^12 * X.peak^8 := by
  refine ⟨run_time,?_⟩
  intro n X t
  exact ⟨high_le X t,run_spec X t⟩

end DSA.Join.Pivot.Outside
