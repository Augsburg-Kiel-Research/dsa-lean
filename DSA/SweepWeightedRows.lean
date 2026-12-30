/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedMarks

@[expose] public section

/-!
# Greedy extension of inherited auxiliary rows

The inherited list has already been filtered to the rows touching the
call. A new request reserves its entire height until the call ends.
Only identifiers and row numbers persist between steps. Every load
is recomputed as a sum of original heights.
-/
namespace DSA.Machine.Tiny

open DSA.Box DSA.Box.Auxiliary DSA.Box.Algorithm Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Initial := ℚ × List Boxing.Entry
abbrev State := ℕ × List Boxing.Entry
abbrev ExtensionInput := Initial × ℕ × List Boxing.Item
abbrev initialCode := encProd encRat (encList Boxing.entryCode)
abbrev stateCode := encProd encUnary (encList Boxing.entryCode)
abbrev extensionCode := encProd initialCode (encProd encUnary (encList Boxing.itemCode))

def occupied (a : List Boxing.Entry) (j : ℕ) :=
  (a.map fun e => if e.2 = j then e.1.1.2.2 else 0).sum

def previous (p : Initial) (j : ℕ) :=
  if p.1 ≤ occupied p.2 j then p.1 else occupied p.2 j

def available (p : Initial) (s : State) (i : Boxing.Item) (j : ℕ) :=
  decide (previous p j + occupied s.2 j + i.1.2.2 ≤ p.1)

def choice (p : Initial) (s : State) (i : Boxing.Item) :=
  ((List.range s.1).find? (available p s i)).getD s.1

def addOne (p : Initial) (s : State) (i : Boxing.Item) : State :=
  let j := choice p s i
  (if j = s.1 then s.1+1 else s.1,(i,j)::s.2)

def insertAll (q : ExtensionInput) : State :=
  q.2.2.reverse.foldl (addOne q.1) (q.2.1,[])

theorem occupied_time : ComputableInPolyTime (fun p : List Boxing.Entry × ℕ =>
    occupied p.1 p.2) (encProd (encList Boxing.entryCode) encUnary) encRat := by
  have he : ComputableInPolyTime (fun p : ℕ × Boxing.Entry =>
      if p.2.2 = p.1 then p.2.1.1.2.2 else 0)
      (encProd encUnary Boxing.entryCode) encRat :=
    ite_decide (decide_eq' (snd _ _).snd' (fst _ _)) (snd _ _).fst'.fst'.snd'.snd' (const 0)
  exact rat_sum.comp (mapWith he (snd _ _) (fst _ _))

theorem previous_time : ComputableInPolyTime (fun p : Initial × ℕ => previous p.1 p.2)
    (encProd initialCode encUnary) encRat := by
  have h := occupied_time.comp ((fst initialCode encUnary).snd'.prod (snd _ _))
  have he := (fst initialCode encUnary).fst'
  exact ite_decide (rat_le' he h) he h

abbrev AddInput := (Initial × State) × Boxing.Item
abbrev addCode := encProd (encProd initialCode stateCode) Boxing.itemCode

theorem available_time : ComputableInPolyTime
    (fun p : AddInput × ℕ => available p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encProd addCode encUnary) encBool := by
  have hp := fst addCode encUnary
  have hprev := previous_time.comp (hp.fst'.fst'.prod (snd _ _))
  have hocc := occupied_time.comp (hp.fst'.snd'.snd'.prod (snd _ _))
  have h := rat_le' (rat_add' (rat_add' hprev hocc) hp.snd'.fst'.snd'.snd') hp.fst'.fst'.fst'
  exact h.of_enc_eq fun _ => rfl

theorem choice_time : ComputableInPolyTime (fun p : AddInput => choice p.1.1 p.1.2 p.2)
    addCode encUnary := by
  have hs := (fst (encProd initialCode stateCode) Boxing.itemCode).snd'.fst'
  exact (findWith available_time id' (range.comp hs)).optionGetDWithInput hs

theorem addOne_time : ComputableInPolyTime (fun p : AddInput => addOne p.1.1 p.1.2 p.2)
    addCode stateCode := by
  have hs := (fst (encProd initialCode stateCode) Boxing.itemCode).snd'
  have hj := choice_time
  have ht := ite_decide (decide_eq' hj hs.fst') (unary_add' hs.fst' (const 1)) hs.fst'
  exact ht.prod (cons' ((snd _ _).prod hj) hs.snd')

theorem choice_le (p : Initial) (s : State) (i : Boxing.Item) :
    choice p s i ≤ s.1 := by
  unfold choice
  cases h : (List.range s.1).find? (available p s i) with
  | none => exact le_rfl
  | some j => exact (List.mem_range.mp (List.mem_of_find?_eq_some h)).le

def Strong (q : ExtensionInput) (ys : List Boxing.Item) (a : State) :=
  a.1 ≤ q.2.1 + ys.length ∧ a.2.length ≤ ys.length ∧
  ∀ e ∈ a.2, e.1 ∈ q.2.2 ∧ e.2 ≤ q.2.1 + ys.length

theorem strong_step (q : ExtensionInput) (ys : List Boxing.Item) (a : State)
    (i : Boxing.Item) (hp : ys ++ [i] <+: q.2.2.reverse) (ha : Strong q ys a) :
    Strong q (ys ++ [i]) (addOne q.1 a i) := by
  have hi : i ∈ q.2.2 := List.mem_reverse.mp (hp.subset (by simp))
  have hj := choice_le q.1 a i
  obtain ⟨hl,hm,hu⟩ := ha
  simp only [Strong,addOne,List.length_append,List.length_cons]
  refine ⟨by split <;> omega,by omega,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hi,hj.trans (by omega)⟩
  · exact ⟨(hu _ he).1,(hu _ he).2.trans (by omega)⟩

def bytes (q : ExtensionInput) := (extensionCode q).length

theorem strong_size (q : ExtensionInput) (ys : List Boxing.Item) (a : State)
    (hp : ys <+: q.2.2.reverse) (ha : Strong q ys a) :
    (stateCode a).length ≤ 2*(2*bytes q)+1 + bytes q*(2*(4*bytes q+1)+1) := by
  have hs : q.2.1 ≤ bytes q ∧ (encList Boxing.itemCode q.2.2).length ≤ bytes q := by
    rw [bytes,extensionCode,length_encProd,length_encProd,length_encProd,encUnary_apply,List.length_replicate]
    omega
  have hy : ys.length ≤ bytes q :=
    (hp.length_le.trans List.length_reverse.le).trans
      ((Cslib.Encoding.length_le_length_encList _ _).trans hs.2)
  obtain ⟨hl,hm,hu⟩ := ha
  rw [stateCode,length_encProd,encUnary_apply,List.length_replicate]
  apply Nat.add_le_add (by omega)
  apply length_encList_le_mul Boxing.entryCode (hm.trans hy)
  intro e he
  obtain ⟨he,hb⟩ := hu _ he
  have ht := (length_le_encList_of_mem _ he).trans hs.2
  rw [Boxing.entryCode,length_encProd,encUnary_apply,List.length_replicate]
  omega

theorem insertAll_time : ComputableInPolyTime insertAll extensionCode stateCode := by
  have hs : PolyBounded (fun q => (extensionCode q).length) bytes := PolyBounded.self
  have h₂ := PolyBounded.const (α := ExtensionInput) (size := fun q => (extensionCode q).length) 2
  have h₁ := PolyBounded.const (α := ExtensionInput) (size := fun q => (extensionCode q).length) 1
  have hb := ((h₂.mul (h₂.mul hs)).add h₁).add
    (hs.mul ((h₂.mul (((PolyBounded.const 4).mul hs).add h₁)).add h₁))
  exact (foldlWith_spec (step := addOne) (fst _ _)
    ((listReverse _).comp (snd _ _).snd') ((snd _ _).fst'.prod (const [])) addOne_time
    Strong (by intro q; simp [Strong]) strong_step hb strong_size).1

end DSA.Machine.Tiny
