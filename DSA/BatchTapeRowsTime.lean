/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeRows

@[expose] public section

namespace DSA.Batch.Code
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The table machine uses binary queue numbers and batch lengths.
The row indices come from a zip and remain unary. -/

open Boxing (Item itemCode)

abbrev numbersCode := encProd encRat (encProd encNat encNat)
abbrev sourceCode := encProd numbersCode (encProd (encList rowCode) (encList encNat))
abbrev objectCode := encProd (encProd encNat encNat) rowCode
abbrev recordCode := encProd objectCode encRat
abbrev queryCode := encProd sourceCode itemCode
abbrev seqCode := encList itemCode

theorem batch_time : ComputableInPolyTime batch numbersCode encRat := by
  have hp := id' (encIn := numbersCode)
  exact rat_div' (rat_mul' hp.fst' (rat_div' (const 1) (rat_natCast.comp hp.snd'.snd')))
    (rat_mul' (const 64) (rat_natCast.comp hp.snd'.fst'))

theorem cutoff_time : ComputableInPolyTime cutoff numbersCode encRat :=
  rat_mul' (fst _ _) batch_time

theorem unit_time : ComputableInPolyTime unit numbersCode encRat :=
  rat_mul' (fst _ _) cutoff_time

theorem volume_time : ComputableInPolyTime volume numbersCode encRat :=
  rat_mul' (rat_add' (const 1) (fst _ _)) batch_time

theorem degree_time : ComputableInPolyTime degree numbersCode encNat := by
  have hp := id' (encIn := numbersCode)
  exact Boxing.ceil_time.comp (rat_div'
    (rat_mul' (rat_natCast.comp hp.snd'.fst') (rat_natCast.comp hp.snd'.snd'))
    (rat_pow' hp.fst' (const 2)))

theorem data_time : ComputableInPolyTime data sourceCode seqCode :=
  (zipIdx rowCode).comp (snd _ _).fst'

theorem label_time : ComputableInPolyTime
    (fun p : Source × Item => label p.1 p.2) queryCode encNat :=
  listGetDWithInput (fst _ _).snd'.snd' (snd _ _).snd' 0

theorem tiny_time : ComputableInPolyTime
    (fun p : Source × Item => decide (tiny p.1 p.2)) queryCode encBool :=
  rat_le' (snd _ _).fst'.snd'.snd' (cutoff_time.comp (fst _ _).fst')

theorem before_trans {i j k : Item} (h : before i j) (g : before j k) : before i k := by
  rcases h with h | ⟨h,h'⟩ <;> rcases g with g | ⟨g,g'⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (h.trans_lt g)
  · exact Or.inr ⟨h.trans g,h'.trans g'⟩

theorem before_total (i j : Item) : before i j ∨ before j i := by
  rcases lt_trichotomy i.1.1 j.1.1 with h | h | h
  · exact .inl (.inl h)
  · rcases le_total i.1.2.1 j.1.2.1 with g | g
    · exact .inl (.inr ⟨h,g⟩)
    · exact .inr (.inr ⟨h.symm,g⟩)
  · exact .inr (.inl h)

theorem fiber_time : ComputableInPolyTime (fun p : Source × ℕ => fiber p.1 p.2)
    (encProd sourceCode encNat) seqCode := by
  have ht : ComputableInPolyTime (fun p : (Source × ℕ) × Item =>
      decide (tiny p.1.1 p.2 ∧ label p.1.1 p.2 = p.1.2))
      (encProd (encProd sourceCode encNat) itemCode) encBool := by
    have hp := fst (encProd sourceCode encNat) itemCode
    have hi := hp.fst'.prod (snd _ _)
    have hh := bool_and' (tiny_time.comp hi) (decide_eq' (label_time.comp hi) hp.snd')
    apply hh.of_enc_eq
    intro x
    simp
  exact filterWith ht id' (data_time.comp (fst _ _))

theorem line_time : ComputableInPolyTime (fun p : Source × ℕ => line p.1 p.2)
    (encProd sourceCode encNat) seqCode := by
  refine mergeSortWithInput (r := fun (_ : Source × ℕ) i j => before i j)
    fiber_time ?_ (fun _ _ _ _ => before_trans) (fun _ => before_total)
  unfold before encCapturedComparison itemCode rowCode
  fun_prop

theorem width_time : ComputableInPolyTime
    (fun p : Source × Item => width p.1 p.2) queryCode encNat :=
  Boxing.ceil_time.comp (rat_div' (batch_time.comp (fst _ _).fst') (snd _ _).fst'.snd'.snd')

theorem rank_time : ComputableInPolyTime (fun p : Source × Item => rank p.1 p.2)
    queryCode encNat := by
  have h := unary_to_binary.comp (idxOfWithInput (line_time.comp ((fst sourceCode itemCode).prod label_time)) (snd _ _))
  apply h.of_enc_eq
  intro x
  simp only [Function.comp_apply,rank]

theorem fetch_time : ComputableInPolyTime (fun p : List Item × ℕ => fetch p.1 p.2)
    (encProd seqCode encNat) itemCode :=
  listHeadDWithInput (Boxing.drop_time (fst _ _) (snd _ _)) (const default)

end DSA.Batch.Code
