/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinLaminarProgram

@[expose] public section

/-!
# Time bound for the laminar-side variant
-/

namespace DSA.Join.Pivot.Downward
open Machine Finset Sparse
open Machine.Boxing (Item item itemCode)
open scoped Classical
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev listCode := encList itemCode

theorem ancestor_time : ComputableInPolyTime
    (fun p : (ℚ × Item) × Item => ancestor p.1.1 p.1.2 p.2)
    (encProd (encProd encRat itemCode) itemCode) encBool := by
  have hp := fst (encProd encRat itemCode) itemCode
  have hi := hp.snd'.fst'
  have hj := (snd (encProd encRat itemCode) itemCode).fst'
  have ht := rat_le' hj.snd'.fst' hp.fst'
  have ha := bool_and.comp (ht.prod (rat_le' hj.fst' hi.fst'))
  have hb := bool_and.comp (ha.prod (rat_le' hi.snd'.fst' hj.snd'.fst'))
  have hc := bool_or.comp ((rat_lt' hj.fst' hi.fst').prod (rat_lt' hi.snd'.fst' hj.snd'.fst'))
  have hd := bool_or.comp (hc.prod (unary_lt' (snd _ _).snd' hp.snd'.snd'))
  exact bool_and.comp (hb.prod hd)

abbrev argCode := encProd encRat (encProd encRat (encProd listCode tableCode))
abbrev answerCode := encProd argCode itemCode

theorem answer_time : ComputableInPolyTime
    (fun p : (ℚ × ℚ × List Item × Table) × Item =>
      answer p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    answerCode encRat := by
  have hp := fst argCode itemCode
  have hi := snd argCode itemCode
  have ha := hp.snd'.snd'
  have hf := filterWith ancestor_time (hp.fst'.prod hi) ha.fst'
  have hh := rat_sum.comp ((ComputableInPolyTime.map (id' (encIn := itemCode)).fst'.snd'.snd').comp hf)
  have he := rat_sub' (rat_sub' hp.snd'.fst' hh) hi.fst'.snd'.snd'
  exact ite_decide (rat_le' hi.fst'.snd'.fst' hp.fst') he
    (Sparse.read_time.comp (ha.snd'.prod hi))

abbrev extCode := encProd encRat (encProd encRat (encProd encRat (encProd listCode tableCode)))

theorem extend_time : ComputableInPolyTime
    (fun p : ℚ × ℚ × ℚ × List Item × Table => extend p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    extCode outputCode := by
  have hp := id' (encIn := extCode)
  have hm := hp.snd'.snd'.snd'
  have hg := straight_time.comp hp.snd'.snd'.fst'
  have hh := hp.snd'.fst'
  have hr := pass_time.comp (hg.prod (hp.fst'.prod
    (hh.prod ((const true).prod (hm.snd'.prod hm.fst')))))
  exact mapWith answer_time (hp.fst'.prod (hh.prod (hm.fst'.prod hr))) hm.fst'

abbrev dataCode := encProd encRat (encProd encRat (encList rowCode))

theorem run_time : ComputableInPolyTime run dataCode outputCode := by
  have hp := id' (encIn := dataCode)
  have ht := hp.fst'
  have hc := hp.snd'.fst'
  have hx := (zipIdx rowCode).comp hp.snd'.snd'
  have hl := peak_time.comp hp.snd'.snd'
  have hw := width_time.comp (hl.prod hc)
  have hs := rat_add' (rat_add' hl (rat_mul' (const 4) hw)) (rat_mul' (const 5) hc)
  have he := filterWith (rat_lt' (fst encRat itemCode) (snd encRat itemCode).fst'.fst') ht hx
  have ha := initial_time.comp (ht.prod hx)
  have hb := center_time.comp (ht.prod (hw.prod hx))
  have hf := extend_time.comp (ht.prod (hl.prod (hc.prod (hx.prod ha))))
  have hg := extend_time.comp (ht.prod (hs.prod (hc.prod (hx.prod hb))))
  exact (ComputableInPolyTime.ite ((listIsEmpty (encA := itemCode)).comp he)
    hf hg).of_enc_eq (fun _ => rfl)

/-- The nested side and the special case of a vacant opposite side. -/
theorem laminarside :
    ComputableInPolyTime run dataCode outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) {t c : ℚ}, Laminar X (side X t false) → 0 < c →
      (∀ i ∈ side X t true, X.height i = c) →
      packed X (if side X t true = ∅ then X.peak else X.peak+4*width X.peak c+5*c)
        (run (t,c,rows X)) := by
  refine ⟨run_time,?_⟩
  intro n X t c hl hc hr
  exact run_spec hl hc hr

end DSA.Join.Pivot.Downward
