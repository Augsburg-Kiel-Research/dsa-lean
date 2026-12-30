/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOddProgram
public import DSA.BoxMachineUnit

@[expose] public section

/-!
# The odd-cycle theorem with a polynomial-time algorithm

Only ordinary binary heights and rational prefix sums appear
in the program. Unit-cell masks and complete palettes are used
exclusively in the proof of correctness.
-/

namespace DSA.Join.Matchings.Code
open Machine Pivot.Sparse
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev vertexCode := encSilentOption itemCode
abbrev walkCode := encList vertexCode
abbrev itemsCode := encList itemCode

theorem evenItem_time : ComputableInPolyTime evenItem itemCode encBool := by
  have hh := (id' (encIn := itemCode)).fst'.snd'.snd'
  exact decide_eq' (binary_mod' (Boxing.floor_time.comp hh) (const 2)) (const 0)

theorem frontList_time : ComputableInPolyTime frontList itemsCode walkCode :=
  (ComputableInPolyTime.map (optionSome itemCode)).comp
    (filterWith (evenItem_time.comp (snd encBool _)) (const false) id')

theorem oddList_time : ComputableInPolyTime oddList itemsCode itemsCode :=
  filterWith (bool_not.comp (evenItem_time.comp (snd encBool _))) (const false) id'

theorem ordered_time {f : Item → ℚ} (hf : ComputableInPolyTime f itemCode encRat) :
    ComputableInPolyTime (ordered f) itemsCode walkCode := by
  have hs : ComputableInPolyTime (sorted f) itemsCode itemsCode := by
    refine mergeSortWithInput (r := fun (_ : List Item) (i j : Item) => f i ≤ f j)
      id' ?_ (fun _ _ _ _ h h' => h.trans h') (fun _ _ _ => le_total _ _)
    unfold encCapturedComparison
    exact rat_le' (hf.comp (fst _ _).snd') (hf.comp (snd _ _))
  have hd := replicate (unary_mod' (length (encL := itemsCode) itemCode) (const 2))
    (const (encOut := vertexCode) none)
  exact (listAppend vertexCode).comp
    (hd.prod ((ComputableInPolyTime.map (optionSome itemCode)).comp hs))

theorem route_time : ComputableInPolyTime route itemsCode walkCode := by
  have hi := (id' (encIn := itemCode)).fst'
  have hl := ordered_time (rat_neg.comp hi.fst')
  have hr := ordered_time hi.snd'.fst'
  exact (weave_time vertexCode none).comp
    ((hl.comp oddList_time).prod (hr.comp oddList_time))

theorem pile_time : ComputableInPolyTime pile itemsCode walkCode := by
  have ha := listAppend vertexCode
  have hb := ha.comp (route_time.prod (const [none]))
  exact ha.comp (frontList_time.prod ((cons vertexCode).comp ((const none).prod hb)))

theorem total_time : ComputableInPolyTime total walkCode encRat := by
  have he := optionGetDWithInput (id' (encIn := vertexCode)) (const ((0,0,1),0))
  exact rat_sum.comp (ComputableInPolyTime.map he.fst'.snd'.snd')

theorem address_time : ComputableInPolyTime
    (fun p : List Vertex × Item => address p.1 p.2)
    (encProd walkCode itemCode) encRat := by
  have hx := fst walkCode itemCode
  have hu := idxOfWithInput hx ((optionSome itemCode).comp (snd _ _))
  have hw : ComputableInPolyTime (fun p : List Vertex × Item => p.1.idxOf (some p.2))
      (encProd walkCode itemCode) encUnary := by
    apply hu.of_enc_eq
    rintro ⟨xs,i⟩
    apply congrArg encUnary
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [Function.comp_apply,List.idxOf_cons,beq_iff_eq] at ih ⊢
      rw [ih]
  exact total_time.comp (listTakeWithInput hx hw)

theorem build_time : ComputableInPolyTime build itemsCode tableCode :=
  mapWith ((snd _ _).prod address_time) pile_time id'

theorem grid_time (r : Bool) : ComputableInPolyTime (fun E => grid E r) encRat gridCode :=
  (const 2).prod (id'.prod (const (if r then 0 else 1)))

abbrev arraysCode := encProd encRat (encProd encRat itemsCode)

theorem arrays_time : ComputableInPolyTime
    (fun p : ℚ × ℚ × List Item => arrays p.1 p.2.1 p.2.2)
    arraysCode outputCode := by
  have hp := id' (encIn := arraysCode)
  have hc := filterWith active_time hp.fst' hp.snd'.snd'
  have he := total_time.comp (frontList_time.comp hc)
  have hl := (grid_time false).comp he
  have hr := (grid_time true).comp he
  have hh := rat_add' hp.snd'.fst' (const 3)
  have ht := build_time.comp hc
  exact plan_time.comp (hl.prod (hr.prod (hp.fst'.prod (hh.prod (ht.prod hp.snd'.snd')))))

theorem program_time : ComputableInPolyTime program Machine.dataCode outputCode := by
  have hp := id' (encIn := Machine.dataCode)
  have hl := peak_time.comp hp.snd'
  have hx := (zipIdx rowCode).comp hp.snd'
  exact (arrays_time.comp (hp.fst'.prod (hl.prod hx))).of_enc_eq (fun _ => rfl)

/-- Theorem oddcycles, at the exact additive constant three. -/
theorem oddcycles :
    ComputableInPolyTime program Machine.dataCode outputCode ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) {t : ℚ} {d : Fin n → ℕ},
      X.Integral d → (∀ i, ¬X.Active i t → X.height i = 2) →
      packed X (X.peak+3) (program (t,Machine.rows X)) :=
  ⟨program_time,@fun _ _ _ _ hd hs => program_spec hd hs⟩

end DSA.Join.Matchings.Code
