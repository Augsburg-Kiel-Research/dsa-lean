/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinStackProgram
public import DSA.JoinSparseTime

@[expose] public section

/-!
# Bit complexity of the two stable stacks
-/

namespace DSA.Join.Pivot.Sparse
open Machine
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem active_time :
    ComputableInPolyTime (fun p : ℚ × Item => active p.1 p.2)
      (encProd encRat itemCode) encBool := by
  have ht := fst encRat itemCode
  have hi := (snd encRat itemCode).fst'
  exact bool_and.comp ((rat_le' hi.fst' ht).prod (rat_lt' ht hi.snd'.fst'))

theorem before_time :
    ComputableInPolyTime (fun p : Cell × Cell => before p.1 p.2)
      (encProd cellCode cellCode) encBool := by
  have hi := fst cellCode cellCode
  have hj := snd cellCode cellCode
  have fi := hi.fst'.fst'
  have fj := hj.fst'.fst'
  have hl := unary_lt' hj.fst'.snd' hi.fst'.snd'
  have hs := bool_or.comp ((rat_lt' fj.fst' fi.fst').prod
    (bool_and.comp ((rat_eq' fj.fst' fi.fst').prod hl)))
  have he := bool_or.comp ((rat_lt' fj.snd'.fst' fi.snd'.fst').prod
    (bool_and.comp ((rat_eq' fj.snd'.fst' fi.snd'.fst').prod hs)))
  exact bool_or.comp ((rat_lt' hj.snd' hi.snd').prod
    (bool_and.comp ((rat_eq' hj.snd' hi.snd').prod he)))

theorem arrange_time : ComputableInPolyTime arrange tableCode tableCode := by
  have hi := snd tableCode cellCode
  have hu := filterWith before_time hi (fst _ _)
  have he := (fst itemCode encRat).fst'.snd'.snd'
  have hs := rat_sum.comp ((ComputableInPolyTime.map he).comp hu)
  exact mapWith (hi.fst'.prod hs) id' id'

abbrev initialCode := encProd encRat (encList itemCode)

theorem initial_time :
    ComputableInPolyTime (fun p : ℚ × List Item => initial p.1 p.2)
      initialCode tableCode := by
  have hi := id' (encIn := itemCode)
  exact arrange_time.comp ((ComputableInPolyTime.map (hi.prod hi.fst'.fst')).comp
    (filterWith active_time (fst _ _) (snd _ _)))

theorem group_time : ComputableInPolyTime (fun p : ℚ × Cell => group p.1 p.2)
    (encProd encRat cellCode) encRat := by
  have hw := fst encRat cellCode
  have he := snd encRat cellCode
  have ht := Boxing.floor_time.comp (rat_div' he.snd' hw)
  have hp := ite_decide (rat_lt' hw he.fst'.fst'.snd'.snd') (const (encOut := encNat) 1) (const 0)
  exact rat_natCast.comp (binary_add' (binary_mul' (const 2) ht) hp)

abbrev centerCode := encProd encRat (encProd encRat (encList itemCode))

theorem center_time :
    ComputableInPolyTime (fun p : ℚ × ℚ × List Item => center p.1 p.2.1 p.2.2)
      centerCode tableCode := by
  have hp := id' (encIn := centerCode)
  have he := (snd encRat cellCode).fst'.prod group_time
  have ht := initial_time.comp (hp.fst'.prod hp.snd'.snd')
  have hs := mapWith he hp.snd'.fst' ht
  exact (arrange_time.comp hs).of_enc_eq (fun _ => rfl)

theorem straight_time : ComputableInPolyTime straight encRat gridCode :=
  id'.prod ((const 0).prod (const 0))

abbrev Standard := ℚ × ℚ × ℚ × ℚ × ℚ × List Item
abbrev standardCode := encProd encRat (encProd encRat (encProd encRat (encProd encRat
  (encProd encRat (encList itemCode)))))

def standard (p : Standard) :=
  let t := p.1
  let w := p.2.1
  let b := p.2.2.1
  let c := p.2.2.2.1
  let H := p.2.2.2.2.1
  let xs := p.2.2.2.2.2
  plan (straight b) (straight c) t H (center t w xs) xs

theorem standard_time : ComputableInPolyTime standard standardCode outputCode := by
  have hp := id' (encIn := standardCode)
  have hx := hp.snd'.snd'.snd'.snd'
  have ht := center_time.comp (hp.fst'.prod (hp.snd'.fst'.prod hx.snd'))
  have hb := straight_time.comp hp.snd'.snd'.fst'
  have hc := straight_time.comp hp.snd'.snd'.snd'.fst'
  exact plan_time.comp (hb.prod (hc.prod (hp.fst'.prod
    (hx.fst'.prod (ht.prod hx.snd')))))

end DSA.Join.Pivot.Sparse
