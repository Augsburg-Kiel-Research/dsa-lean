/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueResolve

@[expose] public section

namespace DSA.Queue.Layer
open Machine.Boxing Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The depth parameter is unary. Counts derived from the peak, including
the allowance for persistent requests, are binary. -/

abbrev planCode := encProd encUnary encNat
abbrev Class := Plan × Chain
abbrev classCode := encProd planCode chainCode
abbrev timesCode := encList encRat
abbrev checkCode := encProd classCode itemCode

theorem r_time : ComputableInPolyTime r planCode encNat :=
  binary_div.comp ((snd _ _).prod (unary_to_binary.comp (fst _ _)))

theorem b_time : ComputableInPolyTime b planCode encNat :=
  binary_add' (binary_div.comp (r_time.prod (unary_to_binary.comp (fst _ _)))) (const 1)

theorem bands_time : ComputableInPolyTime bands planCode encNat :=
  binary_add' (binary_mul' (const 4) (unary_to_binary.comp (fst _ _))) (const 1)

theorem blocks_time : ComputableInPolyTime blocks planCode encNat :=
  binary_mul' (const 3) bands_time

theorem denom_time : ComputableInPolyTime denom planCode encNat :=
  binary_mul' (unary_to_binary.comp (unary_mul' (fst _ _) (fst _ _))) blocks_time

theorem quota_time : ComputableInPolyTime quota planCode encNat :=
  binary_div.comp ((snd _ _).prod denom_time)

theorem common_time : ComputableInPolyTime
    (fun p : Chain × ℚ × ℚ => common p.1 p.2.1 p.2.2)
    (encProd chainCode (encProd encRat encRat)) chainCode := by
  have hh : ComputableInPolyTime (fun p : (ℚ × ℚ) × Item =>
      decide (On p.2 p.1.1 ∧ On p.2 p.1.2)) (encProd (encProd encRat encRat) itemCode)
      encBool := by
    unfold On start stop itemCode rowCode
    fun_prop
  exact filterWith hh (snd _ _) (fst _ _)

abbrev markCode := encProd (encProd classCode timesCode) encRat

theorem appendMark_time : ComputableInPolyTime
    (fun p : (Class × List ℚ) × ℚ =>
      appendMark p.1.1.2 (r p.1.1.1) p.1.2 p.2) markCode timesCode := by
  have ht : ComputableInPolyTime (fun p : (Class × ℚ) × ℚ =>
      decide (r p.1.1.1 < (common p.1.1.2 p.2 p.1.2).length))
      (encProd (encProd classCode encRat) encRat) encBool := by
    have hc := fst (encProd classCode encRat) encRat
    have hh := common_time.comp (hc.fst'.snd'.prod ((snd _ _).prod hc.snd'))
    exact binary_lt' (r_time.comp hc.fst'.fst') (unary_to_binary.comp ((length itemCode).comp hh))
  have p := id' (encIn := markCode)
  have he := anyWith ht (p.fst'.fst'.prod p.snd') p.fst'.snd'
  exact he.ite p.fst'.snd' ((cons encRat).comp (p.snd'.prod p.fst'.snd'))

theorem start_time : ComputableInPolyTime start itemCode encRat := (id' (encIn := itemCode)).fst'.fst'
theorem stop_time : ComputableInPolyTime stop itemCode encRat :=
  (id' (encIn := itemCode)).fst'.snd'.fst'
theorem size_time : ComputableInPolyTime Layer.size itemCode encRat :=
  (id' (encIn := itemCode)).fst'.snd'.snd'

theorem selection_time : ComputableInPolyTime (fun p : Class => selection p.1 p.2)
    classCode timesCode := by
  have ht := ordered_time.comp ((ComputableInPolyTime.map start_time).comp (snd planCode chainCode))
  let inv := fun (_ : Class) (done m : List ℚ) => m.length ≤ done.length ∧ m ⊆ done
  have hp := ht.polyBounded_length
  have hb := hp.mul (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))
  refine (foldlWith_spec (step := fun p : Class => appendMark p.2 (r p.1))
    id' ht (const []) appendMark_time inv (by intro; simp [inv]) ?_ hb ?_).1
  · intro p done m t _ h
    unfold appendMark
    split
    · exact ⟨h.1.trans (by simp),h.2.trans (List.subset_append_left _ _)⟩
    exact ⟨by simpa using h.1,List.cons_subset.mpr ⟨by simp,h.2.trans (List.subset_append_left _ _)⟩⟩
  · intro p done m hd h
    apply length_encList_le_mul encRat
      ((h.1.trans hd.length_le).trans (Cslib.Encoding.length_le_length_encList _ _))
    exact fun _ hi => length_le_encList_of_mem _ (hd.subset (h.2 hi))

theorem hits_time : ComputableInPolyTime (fun p : List ℚ × Item => hits p.1 p.2)
    (encProd timesCode itemCode) timesCode := by
  have hu : ComputableInPolyTime (fun p : Item × ℚ => decide (On p.1 p.2))
      (encProd itemCode encRat) encBool := by
    unfold On start stop itemCode rowCode
    fun_prop
  exact filterWith hu (snd _ _) (fst _ _)

theorem lengthy_time : ComputableInPolyTime (fun p : Class => lengthy p.1 p.2)
    classCode chainCode :=
  filterWith (unary_le.comp ((const 3).prod ((length encRat).comp hits_time))) selection_time (snd _ _)

end DSA.Queue.Layer
