/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePairs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section

/-!
# Computing the intersection parameter on tapes

Enumerate the two lists of pairs, keep the visible cross-class
intersections, and call the polynomial-time slot selector at zero
threshold. The maximum is taken over unary lengths.
-/
namespace DSA.Batch.Change.Intersections
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev recordCode := encProd encRat (encProd encRat encBool)
abbrev pairCode := encProd recordCode recordCode
abbrev timesCode := encProd encRat encRat
abbrev inputCode := encList recordCode

theorem product_time {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (fun xs : List α => xs.product xs) (encList e) (encList (encProd e e)) :=
  flatMapWith (mapWith (id' (encIn := encProd e e)) (snd _ _) (fst _ _)) id' id'

theorem times_time : ComputableInPolyTime times inputCode (encList timesCode) :=
  (product_time encRat).comp (ComputableInPolyTime.map (fst _ _))

theorem seen_time : ComputableInPolyTime (fun z : ℚ × Record => seen z.1 z.2)
    (encProd encRat recordCode) encBool := by
  unfold seen recordCode
  fun_prop

theorem visible_time : ComputableInPolyTime (fun z : (ℚ × ℚ) × Record => visible z.1 z.2)
    (encProd timesCode recordCode) encBool := by
  have h := id' (encIn := encProd timesCode recordCode)
  exact bool_or' (seen_time.comp (h.fst'.fst'.prod h.snd'))
    (seen_time.comp (h.fst'.snd'.prod h.snd'))

theorem overlap_time : ComputableInPolyTime (fun e : Pair =>
    decide (e.1.1 < e.2.2.1 ∧ e.2.1 < e.1.2.1)) pairCode encBool := by
  unfold pairCode recordCode
  fun_prop

theorem keep_time : ComputableInPolyTime (fun z : (ℚ × ℚ) × Pair => keep z.1 z.2)
    (encProd timesCode pairCode) encBool := by
  have h := id' (encIn := encProd timesCode pairCode)
  have hv := bool_and' (visible_time.comp (h.fst'.prod h.snd'.fst'))
    (visible_time.comp (h.fst'.prod h.snd'.snd'))
  have he := ComputableInPolyTime.beq h.snd'.fst'.snd'.snd' h.snd'.snd'.snd'.snd'
  exact bool_and' (bool_and' hv (overlap_time.comp h.snd')) (bool_not.comp he)

theorem interval_time : ComputableInPolyTime interval pairCode rowCode := by
  have h := id' (encIn := pairCode)
  have hl := rat_max.comp (h.fst'.fst'.prod h.snd'.fst')
  have hr := rat_min.comp (h.fst'.snd'.fst'.prod h.snd'.snd'.fst')
  exact hl.prod (hr.prod (const 1))

theorem rowsAt_time : ComputableInPolyTime (fun z : List Record × ℚ × ℚ => rowsAt z.1 z.2)
    (encProd inputCode timesCode) (encList rowCode) :=
  (ComputableInPolyTime.map interval_time).comp
    (filterWith keep_time (snd _ _) ((product_time recordCode).comp (fst _ _)))

theorem value_time : ComputableInPolyTime (fun z : List Record × ℚ × ℚ => value z.1 z.2)
    (encProd inputCode timesCode) encUnary :=
  (length encRat).comp (Project.Pivot.select_time.comp (rowsAt_time.prod (const 0)))

theorem compute_time : ComputableInPolyTime compute inputCode encUnary :=
  (unary_foldl_max 0).comp (mapWith value_time id' times_time)

theorem compute_binary : ComputableInPolyTime compute inputCode encNat :=
  unary_to_binary.comp compute_time

end DSA.Batch.Change.Intersections
