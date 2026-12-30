/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSparseLayout
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

/-!
# Binary cost of a sparse pass

Each assignment is either copied from the central table or made
from an input item and a precomputed candidate. Thus the size of
every intermediate table is polynomial even on malformed inputs.
-/

namespace DSA.Join.Pivot.Sparse
open Machine
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev gridCode := encProd encRat (encProd encRat encRat)
abbrev cellCode := encProd itemCode encRat
abbrev tableCode := encList cellCode
abbrev workCode := encProd outputCode (encProd tableCode (encList itemCode))
abbrev Work := List ℚ × Table × List Item

theorem floorAt_time : ComputableInPolyTime (fun p : Grid × ℕ => floorAt p.1 p.2)
    (encProd gridCode encNat) encRat := by
  have hg := fst gridCode encNat
  have hm := rat_mul' (rat_natCast.comp (snd gridCode encNat)) hg.fst'
  exact rat_add' hm (ite_decide (rat_le' hg.snd'.fst' hm) hg.snd'.snd' (const 0))

theorem first_time : ComputableInPolyTime (fun p : Grid × ℚ => first p.1 p.2)
    (encProd gridCode encRat) encNat := by
  have hg := fst gridCode encRat
  have hx := snd gridCode encRat
  exact binary_min' (Boxing.ceil_time.comp (rat_div' hx hg.fst'))
    (binary_max' (Boxing.ceil_time.comp (rat_div' hg.snd'.fst' hg.fst'))
      (Boxing.ceil_time.comp (rat_div' (rat_sub' hx hg.snd'.snd') hg.fst')))

theorem baseList_time : ComputableInPolyTime (fun p : Grid × Table => baseList p.1 p.2)
    (encProd gridCode tableCode) (encList encNat) := by
  have he := snd gridCode cellCode
  have hh := first_time.comp ((fst gridCode cellCode).prod
    (rat_add' he.snd' he.fst'.fst'.snd'.snd'))
  exact (cons encNat).comp ((const 0).prod (mapWith hh (fst _ _) (snd _ _)))

abbrev optCode := encProd gridCode (encProd encUnary (encProd encRat tableCode))

theorem options_time : ComputableInPolyTime
    (fun p : Grid × ℕ × ℚ × Table => options p.1 p.2.1 p.2.2.1 p.2.2.2) optCode outputCode := by
  have hs : ComputableInPolyTime
      (fun p : (Grid × ℕ) × ℕ => (List.range (p.1.2+1)).map fun k => floorAt p.1.1 (p.2+k))
      (encProd (encProd gridCode encUnary) encNat) outputCode := by
    have hu := fst (encProd gridCode encNat) encUnary
    have hi := floorAt_time.comp (hu.fst'.prod
      (binary_add' hu.snd' (unary_to_binary.comp (snd _ _))))
    have hp := fst (encProd gridCode encUnary) encNat
    exact mapWith hi (hp.fst'.prod (snd _ _)) (range.comp (unary_succ.comp hp.snd'))
  have hp := id' (encIn := optCode)
  have hc := fst (encProd encRat encRat) encRat
  have hf := rat_le' (rat_add' (snd (encProd encRat encRat) encRat) hc.fst') hc.snd'
  have hb := baseList_time.comp (hp.fst'.prod hp.snd'.snd'.snd')
  have hc := flatMapWith hs (hp.fst'.prod hp.snd'.fst') hb
  exact (filterWith hf (hp.fst'.fst'.prod hp.snd'.snd'.fst') hc).of_enc_eq (fun _ => rfl)

theorem clear_time :
    ComputableInPolyTime (fun p : (Item × ℚ) × Cell => clear p.1.1 p.1.2 p.2)
      (encProd cellCode cellCode) encBool := by
  unfold clear cellCode itemCode rowCode
  fun_prop

abbrev tickCode := encProd (encProd outputCode tableCode) itemCode

theorem place_time :
    ComputableInPolyTime (fun p : (List ℚ × Table) × Item => place p.1.1 p.1.2 p.2)
      tickCode tableCode := by
  have he := fst (encProd itemCode tableCode) encRat
  have ha := allWith clear_time (he.fst'.prod (snd _ _)) he.snd'
  have hp := id' (encIn := tickCode)
  have hh := filterWith ha (hp.snd'.prod hp.fst'.snd') hp.fst'.fst'
  exact (cons cellCode).comp ((hp.snd'.prod (listHeadDWithInput hh (const 0))).prod hp.fst'.snd')

def inputSize (p : Work) := (workCode p).length

def invariant (p : Work) (xs : List Item) (a : Table) :=
  a.length = xs.length + p.2.1.length ∧
  ∀ e ∈ a, e ∈ p.2.1 ∨ (e.1 ∈ p.2.2 ∧ (e.2 ∈ p.1 ∨ e.2 = 0))

theorem invariant_step (p : Work) (xs : List Item) (a : Table) (i : Item)
    (hp : xs ++ [i] <+: p.2.2) (ha : invariant p xs a) :
    invariant p (xs ++ [i]) (place p.1 a i) := by
  refine ⟨by simp [place,ha.1]; omega,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · refine Or.inr ⟨hp.subset (by simp),?_⟩
    change (choices p.1 a i).headD 0 ∈ p.1 ∨ (choices p.1 a i).headD 0 = 0
    cases hh : choices p.1 a i with
    | nil => exact Or.inr rfl
    | cons x ys =>
      exact Or.inl (List.mem_filter.mp (show x ∈ choices p.1 a i by rw [hh]; simp)).1
  · exact ha.2 e he

theorem invariant_cost (p : Work) (xs : List Item) (a : Table)
    (hp : xs <+: p.2.2) (ha : invariant p xs a) :
    (tableCode a).length ≤ (2*inputSize p)*(2*(3*inputSize p+1+(encRat 0).length)+1) := by
  have hs : inputSize p = 2*(outputCode p.1).length+1 +
      (2*(tableCode p.2.1).length+1 + (encList itemCode p.2.2).length) := by
    unfold inputSize workCode
    rw [length_encProd,length_encProd]
  have hl := hp.length_le
  have hg := Cslib.Encoding.length_le_length_encList itemCode p.2.2
  have hc := Cslib.Encoding.length_le_length_encList cellCode p.2.1
  apply length_encList_le_mul cellCode
  · rw [ha.1]; unfold tableCode at hs; omega
  intro e he
  rcases ha.2 _ he with h|⟨hi,h⟩
  · have hh := length_le_encList_of_mem cellCode h
    unfold tableCode at hs; omega
  rw [cellCode,length_encProd]
  have hu := length_le_encList_of_mem itemCode hi
  rcases h with h|h
  · have hh := length_le_encList_of_mem encRat h
    unfold outputCode at hs; omega
  · rw [h]; omega

theorem run_time : ComputableInPolyTime (fun p : Work => run p.1 p.2.1 p.2.2)
    workCode tableCode := by
  have hs : PolyBounded inputSize inputSize := PolyBounded.self
  have hp := id' (encIn := workCode)
  exact (foldlWith_spec (step := place) hp.fst' hp.snd'.snd' hp.snd'.fst' place_time invariant
    (by intro p; simp [invariant]; grind) invariant_step
    (((PolyBounded.const 2).mul hs).mul (((PolyBounded.const 2).mul
      ((((PolyBounded.const 3).mul hs).add (PolyBounded.const 1)).add
        (PolyBounded.const (encRat 0).length))).add (PolyBounded.const 1))) invariant_cost).1

abbrev scheduler := encProd encRat (encProd encBool (encList itemCode))

theorem schedule_time : ComputableInPolyTime
    (fun p : ℚ × Bool × List Item => schedule p.1 p.2.1 p.2.2)
    scheduler (encList itemCode) := by
  have ha : ComputableInPolyTime
      (fun p : (ℚ × Bool) × Item => along p.1.1 p.1.2 p.2)
      (encProd (encProd encRat encBool) itemCode) encBool := by
    have hh := fst (encProd encRat encBool) itemCode
    have hi := snd (encProd encRat encBool) itemCode
    exact ComputableInPolyTime.ite hh.snd' (rat_lt' hh.fst' hi.fst'.fst')
      (rat_le' hi.fst'.snd'.fst' hh.fst')
  have hk : ComputableInPolyTime (fun p : Bool × Item => key p.1 p.2)
      (encProd encBool itemCode) encRat :=
    ComputableInPolyTime.ite (fst _ _) (snd _ _).fst'.fst' (rat_neg.comp (snd _ _).fst'.snd'.fst')
  have hp := id' (encIn := scheduler)
  refine mergeSortWithInput (r := fun (x : ℚ × Bool × List Item) (i j : Item) =>
    key x.2.1 i ≤ key x.2.1 j) (filterWith ha (hp.fst'.prod hp.snd'.fst') hp.snd'.snd')
    ?_ (fun _ _ _ _ h h' => h.trans h') (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison
  have hf := fst (encProd scheduler itemCode) itemCode
  have hr := hf.fst'.snd'.fst'
  exact rat_le' (hk.comp (hr.prod hf.snd')) (hk.comp (hr.prod (snd _ _)))

abbrev PassInput := Grid × ℚ × ℚ × Bool × Table × List Item
abbrev passCode := encProd gridCode (encProd encRat (encProd encRat (encProd encBool
  (encProd tableCode (encList itemCode)))))

theorem pass_time : ComputableInPolyTime
    (fun p : PassInput => pass p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    passCode tableCode := by
  have hp := id' (encIn := passCode)
  have he := hp.snd'.snd'.snd'
  have ha := he.snd'.fst'
  have hx := he.snd'.snd'
  have hs := schedule_time.comp (hp.snd'.fst'.prod (he.fst'.prod hx))
  have ho := options_time.comp (hp.fst'.prod (((length itemCode).comp hx).prod
    (hp.snd'.snd'.fst'.prod ha)))
  exact run_time.comp (ho.prod (ha.prod hs))

theorem read_time : ComputableInPolyTime (fun p : Table × Item => read p.1 p.2)
    (encProd tableCode itemCode) encRat := by
  have he : ComputableInPolyTime (fun p : Item × Cell => decide (p.2.1 = p.1))
      (encProd itemCode cellCode) encBool := decide_eq' (snd _ _).fst' (fst _ _)
  have ht := filterWith he (snd tableCode itemCode) (fst _ _)
  exact listHeadDWithInput ((ComputableInPolyTime.map (snd itemCode encRat)).comp ht) (const 0)

abbrev Plans := Grid × Grid × ℚ × ℚ × Table × List Item
abbrev planCode := encProd gridCode (encProd gridCode (encProd encRat (encProd encRat
  (encProd tableCode (encList itemCode)))))

theorem plan_time : ComputableInPolyTime
    (fun p : Plans => plan p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    planCode outputCode := by
  have ht := fst (encProd encRat (encProd tableCode tableCode)) itemCode
  have hi := snd (encProd encRat (encProd tableCode tableCode)) itemCode
  have he := ite_decide (rat_lt' ht.fst' hi.fst'.fst') (read_time.comp (ht.snd'.snd'.prod hi))
    (read_time.comp (ht.snd'.fst'.prod hi))
  have hp := id' (encIn := planCode)
  have hx := hp.snd'.snd'.snd'.snd'
  have hs := hp.snd'.snd'.fst'
  have hh := hp.snd'.snd'.snd'.fst'
  have ha := pass_time.comp (hp.fst'.prod (hs.prod (hh.prod ((const false).prod hx))))
  have hb := pass_time.comp (hp.snd'.fst'.prod (hs.prod (hh.prod ((const true).prod hx))))
  exact mapWith he (hs.prod (ha.prod hb)) hx.snd'

end DSA.Join.Pivot.Sparse
