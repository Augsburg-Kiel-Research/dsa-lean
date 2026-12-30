/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotSpec
public import DSA.PeakMachine
public import DSA.QueueMarksTape

@[expose] public section

namespace DSA.Project.Pivot

open Machine Machine.Boxing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev rsCode := encList rowCode
abbrev tsCode := encList encRat
abbrev scanCode := encProd rsCode encRat
abbrev stepCode := encProd (encProd scanCode tsCode) encRat

theorem inGap_time : ComputableInPolyTime (fun z : (List ℚ × ℚ) × Row =>
    inGap z.1.1 z.1.2 z.2) (encProd (encProd tsCode encRat) rowCode) encBool := by
  let code := encProd (encProd tsCode encRat) rowCode
  have h := id' (encIn := code)
  exact bool_and' (rat_le' h.fst'.snd' h.snd'.fst')
    (allWith (rat_le' (fst _ _) (snd _ _)) h.snd'.snd'.fst' h.fst'.fst')

theorem step_time : ComputableInPolyTime (fun z : ((List Row × ℚ) × List ℚ) × ℚ =>
    step z.1.1.1 z.1.1.2 z.1.2 z.2) stepCode tsCode := by
  have h := id' (encIn := stepCode)
  have he := filterWith inGap_time (h.fst'.snd'.prod h.snd') h.fst'.fst'.fst'
  have ht := rat_le' (peak_time.comp he) h.fst'.fst'.snd'
  refine (ht.ite h.fst'.snd' ((cons encRat).comp (h.snd'.prod h.fst'.snd'))).of_enc_eq fun z => ?_
  simp only [step, Function.comp_apply,decide_eq_true_eq]

theorem first_time : ComputableInPolyTime (fun rs : List Row => rs.map Prod.fst)
    rsCode tsCode := ComputableInPolyTime.map (fst _ _)

theorem last_time : ComputableInPolyTime (fun rs : List Row => rs.map fun r => r.2.1)
    rsCode tsCode := ComputableInPolyTime.map (snd _ _).fst'

theorem select_time : ComputableInPolyTime (fun z : List Row × ℚ =>
    select z.1 z.2) scanCode tsCode := by
  have ht := (listReverse encRat).comp (ordered_time.comp (first_time.comp (fst rsCode encRat)))
  let inv := fun (_ : List Row × ℚ) (done m : List ℚ) => m.length ≤ done.length ∧ m ⊆ done
  have hp := ht.polyBounded_length
  have hb := hp.mul (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))
  refine (foldlWith_spec (step := fun z : List Row × ℚ => step z.1 z.2)
    id' ht (const []) step_time inv (by intro; simp [inv]) ?_ hb ?_).1
  · intro p done m t _ h
    unfold step
    split
    · exact ⟨h.1.trans (by simp),h.2.trans (List.subset_append_left _ _)⟩
    exact ⟨by simpa using h.1,List.cons_subset.mpr ⟨by simp,h.2.trans (List.subset_append_left _ _)⟩⟩
  · intro p done m hd h
    apply length_encList_le_mul encRat
      ((h.1.trans hd.length_le).trans (Cslib.Encoding.length_le_length_encList _ _))
    exact fun _ hi => length_le_encList_of_mem _ (hd.subset (h.2 hi))

theorem crosses_time : ComputableInPolyTime (fun z : (ℚ × ℚ) × Row =>
    crosses z.1.1 z.1.2 z.2) (encProd (encProd encRat encRat) rowCode) encBool := by
  unfold crosses rowCode
  fun_prop

theorem weight_time : ComputableInPolyTime (fun z : (List Row × ℚ) × ℚ =>
    weight z.1.1 z.1.2 z.2) (encProd scanCode encRat) encRat := by
  have h := id' (encIn := encProd scanCode encRat)
  have hf := filterWith crosses_time (h.fst'.snd'.prod h.snd') h.fst'.fst'
  exact rat_sum.comp ((ComputableInPolyTime.map (snd _ _).snd').comp hf)

theorem ends_time : ComputableInPolyTime ends rsCode tsCode :=
  ordered_time.comp ((listAppend encRat).comp (first_time.prod last_time))

theorem cuts_time : ComputableInPolyTime (fun z : (List Row × ℚ) × ℚ =>
    cuts z.1.1 z.1.2 z.2) (encProd scanCode encRat) tsCode := by
  have ht := fst (encProd scanCode encRat) encRat
  exact filterWith (rat_le' (weight_time.comp (ht.fst'.prod (snd _ _))) ht.snd') id'
    (ends_time.comp (fst _ _).fst')

end DSA.Project.Pivot
