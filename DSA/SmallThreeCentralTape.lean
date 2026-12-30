/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThreeCentralOrder

@[expose] public section

/-!
# Binary-tape implementation of the central-slot extension

The precision of the three boxing calls has a binary encoding.
Even if the central heights are much larger than the number of
requests, the same polynomial-time routine is therefore sufficient.
-/
namespace DSA.Machine.Boxing.Fine.Three.Central
open DSA.Join.Pivot DSA.Join.Pivot.Sparse
open DSA.Box.Fine.Three (Class accuracy order_ge_two excess excess_bound excess_square groups)
open DSA.Box.Algorithm (level Good Trays)
open Layers (Cells encode container Agrees)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Input := ℚ × ℕ × ℚ × ℚ × List Item
abbrev inputCode := encProd encRat (encProd encNat
  (encProd encRat (encProd encRat (encList itemCode))))

def setup (t L : ℚ) (xs : List Item) : Input :=
  (t,accuracy (level L 1),span L,L+error L,xs)

def parameters (p : ℚ × List Row) := setup p.1 (peak p.2) p.2.zipIdx

def table (p : Input) (gs : Cells) :=
  let ys := Outside.objects 6 (Outside.center p.1 p.2.2.2.2) gs
  ys.zip (standard (p.1,p.2.2.1,6,6,p.2.2.2.1,ys))

def atItem (p : Input) (i : Item) :=
  let result := all (p.2.1,i,Outside.outside p.1 p.2.2.2.2)
  DSA.Join.Pivot.Sparse.read (table p result.1) (Outside.parent p.1 6 result.1 i) + result.2

def addresses (p : Input) := p.2.2.2.2.map (atItem p)

def run (p : ℚ × List Row) := addresses (parameters p)

theorem parameters_time : ComputableInPolyTime parameters Machine.dataCode inputCode := by
  have hp := id' (encIn := Machine.dataCode)
  have hl := peak_time.comp hp.snd'
  have hs := accuracy_time.comp (level_time.comp (hl.prod (const 1)))
  have he := rat_div' (rat_mul' (const 150000) hl) (rat_natCast.comp hs)
  have hw := width_time.comp ((rat_add' hl he).prod (const 6))
  have hh := rat_add' hl (rat_add' (rat_add' he (rat_mul' (const 4) hw)) (const 30))
  exact hp.fst'.prod (hs.prod (hw.prod (hh.prod ((zipIdx rowCode).comp hp.snd'))))

theorem table_time : ComputableInPolyTime (fun p : Input × Cells => table p.1 p.2)
    (encProd inputCode boxesCode) tableCode := by
  have hp := fst inputCode boxesCode
  have hu := hp.snd'.snd'
  have hd := filterWith active_time hp.fst' hu.snd'.snd'
  have hy := Outside.objects_time.comp ((const 6).prod (hd.prod (snd _ _)))
  have hz := standard_time.comp (hp.fst'.prod (hu.fst'.prod ((const 6).prod ((const 6).prod
    (hu.snd'.fst'.prod hy)))))
  exact ((zip itemCode encRat).comp (hy.prod hz)).of_enc_eq (fun _ => rfl)

theorem atItem_time : ComputableInPolyTime (fun p : Input × Item => atItem p.1 p.2)
    (encProd inputCode itemCode) encRat := by
  have hp := fst inputCode itemCode
  have hi := snd inputCode itemCode
  have hx := Outside.outside_time.comp (hp.fst'.prod hp.snd'.snd'.snd'.snd')
  have hr := all_time.comp (hp.snd'.fst'.prod (hi.prod hx))
  have hs := table_time.comp (hp.prod hr.fst')
  have hf := Outside.parent_time.comp (hp.fst'.prod ((const 6).prod (hr.fst'.prod hi)))
  exact (rat_add' (Sparse.read_time.comp (hs.prod hf)) hr.snd').of_enc_eq (fun _ => rfl)

theorem addresses_time : ComputableInPolyTime addresses inputCode outputCode :=
  mapWith atItem_time id' (id' (encIn := inputCode)).snd'.snd'.snd'.snd'

theorem run_time : ComputableInPolyTime run Machine.dataCode outputCode :=
  addresses_time.comp parameters_time

end DSA.Machine.Boxing.Fine.Three.Central
