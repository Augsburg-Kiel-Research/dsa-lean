/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchProgram
public import DSA.BoxMachineColor

@[expose] public section

/-!
# One contraction and one expansion on tapes

The alphabet of vertices is arbitrary. Only equality tests and
copying are needed, and both list cuts use unary positions.
-/

namespace DSA.Join.Matchings.Code
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} [DecidableEq α] (enc : α ↪ List Bool)

abbrev edgeCode := encProd enc enc
abbrev pairsCode := encList (edgeCode enc)
abbrev editCode := encProd (edgeCode enc) (edgeCode enc)
abbrev editsCode := encList (editCode enc)
abbrev workCode := encProd (pairsCode enc) (editsCode enc)
abbrev pullCode := encProd enc (pairsCode enc)
abbrev pieceCode := encProd (pairsCode enc) (encProd (edgeCode enc) (pairsCode enc))
abbrev stageCode := encProd (pairsCode enc) (edgeCode enc)
abbrev writeCode := encProd (pairsCode enc) (editCode enc)

theorem chosen_time : ComputableInPolyTime
    (fun p : α × Pairs α => chosen p.1 p.2) (pullCode enc) (edgeCode enc) := by
  have ha := fst enc (edgeCode enc)
  have he := snd enc (edgeCode enc)
  have ht := bool_or.comp ((decide_eq' he.fst' ha).prod (decide_eq' he.snd' ha))
  have hp := fst enc (pairsCode enc)
  exact listHeadDWithInput (filterWith ht hp (snd _ _)) (hp.prod hp)

theorem partner_time : ComputableInPolyTime
    (fun p : α × Pairs α => partner p.1 p.2) (pullCode enc) enc := by
  have he := chosen_time enc
  exact ite_decide (decide_eq' he.fst' (fst _ _)) he.snd' he.fst'

theorem replace_time : ComputableInPolyTime
    (fun p : Pairs α × Edge α × Pairs α => replace p.1 p.2.1 p.2.2)
    (pieceCode enc) (pairsCode enc) := by
  have hp := id' (encIn := pieceCode enc)
  have hn := idxOfWithInput hp.fst' hp.snd'.fst'
  have hu := listTakeWithInput hp.fst' hn
  have hv := listDropWithInput hp.fst' (unary_succ.comp hn)
  have hg := listAppend (edgeCode enc)
  exact hg.comp (hu.prod (hg.comp (hp.snd'.snd'.prod hv)))

theorem rest_time : ComputableInPolyTime (fun p : α × Pairs α => rest p.1 p.2)
    (pullCode enc) (pairsCode enc) :=
  (replace_time enc).comp ((snd _ _).prod ((chosen_time enc).prod (const [])))

theorem instruction_time : ComputableInPolyTime
    (fun p : Pairs α × Edge α => instruction p.1 p.2) (stageCode enc) (editCode enc) := by
  have hp := id' (encIn := stageCode enc)
  have ht := hp.snd'.fst'.prod hp.fst'
  have hc := (partner_time enc).comp ht
  have hd := (partner_time enc).comp (hp.snd'.snd'.prod ((rest_time enc).comp ht))
  exact hp.snd'.prod (hc.prod hd)

theorem advance_time : ComputableInPolyTime
    (fun p : Pairs α × Edge α => advance p.1 p.2) (stageCode enc) (pairsCode enc) := by
  have hp := id' (encIn := stageCode enc)
  have he := (instruction_time enc).snd'
  have hr := (rest_time enc).comp (hp.snd'.fst'.prod hp.fst')
  have hs := (rest_time enc).comp (hp.snd'.snd'.prod hr)
  exact ite_decide (decide_eq' he.fst' hp.snd'.snd') hr ((cons _).comp (he.prod hs))

theorem write_time : ComputableInPolyTime
    (fun p : Pairs α × Edit α => write p.1 p.2) (writeCode enc) (pairsCode enc) := by
  have hp := id' (encIn := writeCode enc)
  have hw := hp.fst'
  have hx := hp.snd'.fst'
  have hy := hp.snd'.snd'
  have hs := cons (edgeCode enc)
  have h₁ := hy.fst'.prod hx.fst'
  have h₂ := hx.snd'.prod hy.snd'
  have h₃ := hy.snd'.prod hx.snd'
  have h₄ := hx.fst'.prod hy.fst'
  have ht := hs.comp (h₁.prod (hs.comp (h₂.prod (const []))))
  have hu := hs.comp (h₃.prod (hs.comp (h₄.prod (const []))))
  exact ite_decide (decide_eq' hy.fst' hx.snd') (hs.comp (hx.prod hw))
    (ite_decide (decide_mem hw hy)
      ((replace_time enc).comp (hw.prod (hy.prod ht)))
      ((replace_time enc).comp (hw.prod ((hy.snd'.prod hy.fst').prod hu))))

abbrev Work (α : Type) := Pairs α × List (Edit α)

def step (p : Work α) (e : Edge α) := (advance p.1 e,instruction p.1 e :: p.2)

theorem step_time : ComputableInPolyTime
    (fun p : Work α × Edge α => step p.1 p.2)
    (encProd (workCode enc) (edgeCode enc)) (workCode enc) := by
  have hp := fst (workCode enc) (edgeCode enc)
  have he := hp.fst'.prod (snd _ _)
  exact ((advance_time enc).comp he).prod
    ((cons _).comp (((instruction_time enc).comp he).prod hp.snd'))

theorem run_eq (P Q : Pairs α) (xs : List (Edit α)) :
    (Q.foldl step (P,xs)).2.foldl write [] = xs.foldl write (contract P Q) := by
  induction Q generalizing P xs with
  | nil => rfl
  | cons e Q ih => rw [List.foldl_cons,step,ih,List.foldl_cons,contract]

end DSA.Join.Matchings.Code
