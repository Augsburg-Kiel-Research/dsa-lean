/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueMarksTape

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The two counters, one-stage classification and the calls to the
common-slot algorithm use no enumeration up to a binary parameter. -/

abbrev cellCode := encProd encNat encNat

theorem prior_time : ComputableInPolyTime (fun p : List ℚ × ℚ => prior p.1 p.2)
    (encProd timesCode encRat) encNat :=
  unary_to_binary.comp ((length encRat).comp
    (filterWith (rat_lt' (snd _ _) (fst _ _)) (snd _ _) (fst _ _)))

theorem passed_time : ComputableInPolyTime (fun p : List ℚ × ℚ => passed p.1 p.2)
    (encProd timesCode encRat) encNat :=
  unary_to_binary.comp ((length encRat).comp
    (filterWith (rat_le' (snd _ _) (fst _ _)) (snd _ _) (fst _ _)))

theorem clocks_time : ComputableInPolyTime (fun p : Class => clocks p.1 p.2)
    classCode timesCode :=
  (listAppend encRat).comp (((ComputableInPolyTime.map start_time).comp lengthy_time).prod
    ((ComputableInPolyTime.map stop_time).comp lengthy_time))

theorem cell_time : ComputableInPolyTime (fun p : Class × Item => cell p.1.1 p.1.2 p.2)
    checkCode cellCode := by
  have hc := fst classCode itemCode
  have ht := start_time.comp (snd classCode itemCode)
  have he := passed_time.comp ((clocks_time.comp hc).prod ht)
  exact (prior_time.comp ((selection_time.comp hc).prod ht)).prod
    (binary_div.comp (he.prod (b_time.comp hc.fst')))

theorem fin_time : ComputableInPolyTime (fun p : Class × Item =>
    fin (selection p.1.1 p.1.2) (clocks p.1.1 p.1.2) (b p.1.1) p.2) checkCode cellCode := by
  have hc := fst classCode itemCode
  have ht := stop_time.comp (snd classCode itemCode)
  have he := prior_time.comp ((clocks_time.comp hc).prod ht)
  exact (prior_time.comp ((selection_time.comp hc).prod ht)).prod
    (binary_div.comp (he.prod (b_time.comp hc.fst')))

theorem next_time : ComputableInPolyTime (fun p : Class => next p.1 p.2)
    classCode chainCode :=
  filterWith (decide_eq' cell_time fin_time) id' (snd _ _)

theorem short_time : ComputableInPolyTime (fun p : Class => short p.1 p.2)
    classCode chainCode := by
  have ht := hits_time.comp ((selection_time.comp (fst classCode itemCode)).prod (snd _ _))
  have hl := binary_lt' (unary_to_binary.comp ((length encRat).comp ht)) (const 3)
  exact filterWith (bool_and' (bool_not.comp (decide_eq' cell_time fin_time)) hl) id' (snd _ _)

theorem block_time : ComputableInPolyTime (fun p : Class × Item =>
    block p.1.1 (cell p.1.1 p.1.2 p.2)) checkCode encNat := by
  have hb := bands_time.comp (fst classCode itemCode).fst'
  exact binary_add' (binary_mul' (binary_mod' cell_time.fst' (const 3)) hb)
    (binary_mod' cell_time.snd' hb)

theorem same_cell_time : ComputableInPolyTime (fun p : (Class × Item) × Item =>
    decide (cell p.1.1.1 p.1.1.2 p.2 = cell p.1.1.1 p.1.1.2 p.1.2))
    (encProd checkCode itemCode) encBool := by
  have hp := fst checkCode itemCode
  exact decide_eq' (cell_time.comp (hp.fst'.prod (snd _ _))) (cell_time.comp hp)

theorem cohort_time : ComputableInPolyTime (fun p : Class × Item => cohort p.1.1 p.1.2 p.2)
    checkCode chainCode := filterWith same_cell_time id' (short_time.comp (fst _ _))

theorem children_time : ComputableInPolyTime (fun p : Class × Item =>
    children p.1.1 p.1.2 (cell p.1.1 p.1.2 p.2)) checkCode chainCode :=
  filterWith same_cell_time id' (next_time.comp (fst _ _))

theorem window_time : ComputableInPolyTime (fun p : Class × Item => window p.1.1 p.1.2 p.2)
    checkCode itemCode :=
  ((Layers.lo_time.comp children_time).prod ((Layers.hi_time.comp children_time).prod
    (const 1))).prod (const 0)

theorem subsetLinks_time : ComputableInPolyTime
    (fun p : Class × Item => subsetLinks p.1.1 p.1.2 p.2) checkCode linksCode :=
  (links_time.comp (cohort_time.prod (denom_time.comp (fst classCode itemCode).fst'))).of_enc_eq
    fun _ => rfl

theorem omission_time : ComputableInPolyTime (fun p : Class × Item => omission p.1.1 p.1.2 p.2)
    checkCode chainCode := lost_time.comp (cohort_time.prod (denom_time.comp (fst _ _).fst'))

theorem paint_time : ComputableInPolyTime (fun p : Class × Item => paint p.1.1 p.1.2 p.2)
    checkCode encNat :=
  unary_to_binary.comp (read_time.comp
    ((draw_time.comp ((const []).prod (lengthy_time.comp (fst _ _)))).prod (snd _ _)))

end DSA.Queue.Layer
