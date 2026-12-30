/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepMenuBuild

@[expose] public section

/-!
# Machine costs of producing the menu

The degree and the available padding are unary, while counts, widths,
heights and endpoints are binary. Only a count bounded by the available
padding is converted to unary for enumeration.
-/
namespace DSA.Machine.SweepTape
open DSA.Parameters DSA.Reserve.Scales
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev faceCode := encProd encBool (encProd encBool (encProd encRat (encProd encRat encRat)))
abbrev inputRowsCode := encProd encUnary (encProd encUnary (encList rowCode))

variable {α : Type} {E : α ↪ Tape} {D j k i p : α → ℕ} {h : α → ℚ}

theorem base_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun x => Parameters.base (D x)) E encNat :=
  binary_mul' (const (10^6)) (binary_pow' (binary_pow' (unary_to_binary.comp hd) (const 6)) (const 6))

theorem count_time (hd : ComputableInPolyTime D E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => count (Parameters.base (D x)) (j x)) E encNat :=
  binary_mul' (binary_mul' (binary_pow' (base_time hd) (const 400))
    (binary_mul' (const 2) (binary_pow' (base_time hd) (const 6))))
    (binary_pow' (binary_mul' (const 2) (binary_pow' (base_time hd) (const 49))) hj)

theorem width_time (hd : ComputableInPolyTime D E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => w (Parameters.base (D x)) (j x)) E encRat :=
  rat_div' (const 1) (rat_natCast.comp (count_time hd hj))

theorem band_time (hd : ComputableInPolyTime D E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => band (Parameters.base (D x)) (j x)) E encRat :=
  rat_mul' (rat_mul' (const 2) (rat_natCast.comp (base_time hd))) (width_time hd hj)

theorem beta_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun x => β (Parameters.base (D x))) E encRat :=
  rat_div' (const 1) (rat_pow' (rat_natCast.comp (base_time hd)) (const 15))

theorem error_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun x => error (D x)) E encRat :=
  rat_div' (const 1) (rat_natCast.comp (base_time hd))

theorem stretch_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun x => 1 + error (D x)) E encRat :=
  rat_add' (const 1) (error_time hd)

theorem main_time (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun x => Address.main (D x)) E encRat :=
  rat_mul' (stretch_time hd) (stretch_time hd)

theorem extra_time (hd : ComputableInPolyTime D E encUnary) (hh : ComputableInPolyTime h E encRat) :
    ComputableInPolyTime (fun x => extra (D x) (h x)) E faceCode := by
  have ho : ComputableInPolyTime (fun x => Address.overflow (D x)) E encRat :=
    rat_div' (const 128) (rat_natCast.comp (unary_to_binary.comp hd))
  exact (rat_lt' hh (band_time hd (const 0))).prod ((const true).prod
    ((main_time hd).prod ((rat_mul' (stretch_time hd) (rat_add' (stretch_time hd) ho)).prod ho)))

theorem ordinary_time (hd : ComputableInPolyTime D E encUnary)
    (hj : ComputableInPolyTime j E encUnary) (hi : ComputableInPolyTime i E encUnary)
    (hh : ComputableInPolyTime h E encRat) :
    ComputableInPolyTime (fun x => ordinary (D x) (j x) (i x) (h x)) E faceCode := by
  have hw := width_time hd hj
  have hl := rat_mul' (rat_natCast.comp (unary_to_binary.comp hi)) hw
  exact (rat_le' hh (rat_mul' (beta_time hd) hw)).prod ((const true).prod
    ((rat_mul' (main_time hd) hl).prod
      ((rat_mul' (main_time hd) (rat_add' hl hw)).prod (rat_mul' (stretch_time hd) hw))))

theorem reservation_time (hd : ComputableInPolyTime D E encUnary)
    (hi : ComputableInPolyTime i E encUnary) (hk : ComputableInPolyTime k E encUnary)
    (hh : ComputableInPolyTime h E encRat) :
    ComputableInPolyTime (fun x => reservation (D x) (i x) (k x) (h x)) E faceCode := by
  have hj := unary_add' hd (const 1)
  have hw := width_time hd hj
  have hl := rat_mul' (rat_natCast.comp (unary_to_binary.comp hi)) hw
  have hr := rat_mul' (rat_natCast.comp (unary_to_binary.comp hk)) hw
  have hb := bool_and.comp ((rat_le' (band_time hd hj) hh).prod (rat_le' (rat_add' hl hh) hr))
  exact hb.prod ((const false).prod ((rat_mul' (main_time hd) hl).prod
    ((rat_mul' (main_time hd) hr).prod (const 0))))

theorem slots_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => slots (p x) (D x) (j x)) E (encList encUnary) :=
  range.comp (binary_min_unary' hp (count_time hd hj))

theorem cuts_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) :
    ComputableInPolyTime (fun x => cutList (p x) (D x)) E (encList encUnary) :=
  range.comp (unary_add' (binary_min_unary' hp (count_time hd (unary_add' hd (const 1)))) (const 1))

theorem grids_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) (hh : ComputableInPolyTime h E encRat) :
    ComputableInPolyTime (fun x => grids (p x) (D x) (h x)) E (encList faceCode) := by
  unfold grids
  apply cons' (extra_time hd hh)
  apply flatMapWithInput (range.comp (unary_add' hd (const 2)))
  apply mapWithInput (slots_time (hp.comp (fst _ _)) (hd.comp (fst _ _)) (snd _ _))
  exact ordinary_time (hd.comp (fst _ _).fst') (fst _ _).snd' (snd _ _) (hh.comp (fst _ _).fst')

theorem privates_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) (hh : ComputableInPolyTime h E encRat) :
    ComputableInPolyTime (fun x => privates (p x) (D x) (h x)) E (encList faceCode) := by
  unfold privates
  apply flatMapWithInput (cuts_time hp hd)
  apply mapWithInput ((cuts_time hp hd).comp (fst _ _))
  exact reservation_time (hd.comp (fst _ _).fst') (fst _ _).snd' (snd _ _) (hh.comp (fst _ _).fst')

theorem placeOf_time : ComputableInPolyTime placeOf (encProd faceCode encUnary) placeCode := by
  unfold placeOf
  fun_prop

theorem boundOf_time : ComputableInPolyTime boundOf (encProd faceCode encUnary) boundCode := by
  unfold boundOf
  fun_prop

theorem options_time (hp : ComputableInPolyTime p E encUnary)
    (hd : ComputableInPolyTime D E encUnary) (hh : ComputableInPolyTime h E encRat) :
    ComputableInPolyTime (fun x => options (p x) (D x) (h x)) E (encList placeCode) :=
  (ComputableInPolyTime.map placeOf_time).comp ((zipIdx faceCode).comp
    (listAppend' (grids_time hp hd hh) (privates_time hp hd hh)))

theorem build_time : ComputableInPolyTime build inputRowsCode payloadCode := by
  unfold build
  apply ComputableInPolyTime.prod
  · exact (ComputableInPolyTime.map boundOf_time).comp ((zipIdx faceCode).comp
      (grids_time (fst _ _) (snd _ _).fst' (const 0)))
  · apply mapWithInput ((zipIdx rowCode).comp (snd _ _).snd')
    unfold offer
    refine ((snd _ _).snd'.prod (snd _ _).fst').prod
      (options_time (fst _ _).fst' (fst _ _).snd'.fst' ?_)
    unfold rowCode
    fun_prop

end DSA.Machine.SweepTape
