/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTape

@[expose] public section

namespace DSA.Batch.Fast
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The number of queues is discovered after the first transformation.
A counter first writes the unary accuracy parameter. The resulting
register and the original tape suffice to compute the second counter.
Only then does the machine begin to double its credit for the sweep. -/

namespace Padding
open Code Code.Credit

abbrev Data := ℕ × Tape
abbrev Padded := ℕ × Data
abbrev Registers := ℕ × Padded
abbrev State := Option Registers
abbrev unaryCode := encProd encUnary encBits
abbrev paddedCode := encProd encUnary unaryCode
abbrev registerCode := encProd encNat paddedCode
abbrev stateCode := encSilentOption registerCode

variable (d : Tape → ℕ) (D : Data → ℕ) (w : Tape)

def init (w : Tape) : State := some (d w,0,0,w)

def advance (r : Registers) : State :=
  if r.2.1 = 0 then
    if r.1 = 0 then some (turns (D r.2.2),1,r.2.2)
    else some (r.1-1,0,r.2.2.1+1,r.2.2.2)
  else
    if r.1 = 0 then none
    else some (r.1-1,r.2.1+r.2.1,r.2.2)

def tick (s : State) := advance D (s.getD default)

def read (s : State) := (s.getD default).2

theorem init_time (hd : ComputableInPolyTime d encBits encNat) :
    ComputableInPolyTime (init d) encBits stateCode :=
  (optionSome registerCode).comp (hd.prod ((const 0).prod ((const 0).prod id')))

theorem advance_time (hD : ComputableInPolyTime D unaryCode encNat) :
    ComputableInPolyTime (advance D) registerCode stateCode := by
  have hp := id' (encIn := registerCode)
  have hu := hp.snd'.fst'
  have hg := hp.snd'.snd'
  have hn := binary_sub' hp.fst' (const 1)
  have hz := decide_eq' hp.fst' (const 0)
  unfold advance
  refine ite_decide (decide_eq' hu (const 0)) (ite_decide hz ?_ ?_) (ite_decide hz (const none) ?_)
  all_goals apply (optionSome registerCode).comp
  · exact (turns_time.comp (hD.comp hg)).prod ((const 1).prod hg)
  · exact hn.prod ((const 0).prod ((unary_succ.comp hg.fst').prod hg.snd'))
  · exact hn.prod ((unary_add.comp (hu.prod hu)).prod hg)

theorem tick_time (hD : ComputableInPolyTime D unaryCode encNat) :
    ComputableInPolyTime (tick D) stateCode stateCode :=
  (advance_time D hD).comp (optionGetDWithInput id' (const _))

theorem read_time : ComputableInPolyTime read stateCode paddedCode :=
  (optionGetDWithInput (encA := stateCode) (encB := registerCode) id' (const _)).snd'

def rounds (w : Tape) := d w + 1 + turns (D (d w,w))

theorem first {n : ℕ} (hn : n ≤ d w) :
    (tick D)^[n] (init d w) = some (d w - n,0,n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    simp [tick,advance,show d w - n ≠ 0 by omega,Nat.sub_sub]

theorem second {n : ℕ} (hn : n ≤ turns (D (d w,w))) :
    (tick D)^[d w + 1 + n] (init d w) =
      some (turns (D (d w,w))-n,2^n,d w,w) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,Function.iterate_succ_apply',first d D w le_rfl]
    simp [tick,advance]
  | succ n ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',ih (by omega)]
    have hh : turns (D (d w,w))-n ≠ 0 := by omega
    simp [tick,advance,hh,pow_succ,Nat.sub_sub,mul_two]

theorem last :
    (tick D)^[rounds d D w] (init d w) = some (0,Batch.budget (D (d w,w)),d w,w) := by
  rw [rounds,second d D w le_rfl,Nat.sub_self]
  rfl

theorem stops : stateCode ((tick D)^[rounds d D w+1] (init d w)) = [] := by
  rw [Function.iterate_succ_apply',last]
  simp [tick,advance,stateCode,Batch.budget]

variable (h : ∀ x : Data, x.1 ≤ D x)
include h

theorem bound : d w ≤ turns (D (d w,w)) := by
  refine (h (d w,w)).trans ?_
  unfold turns
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2709)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem trajectory {n : ℕ} (hn : n ≤ rounds d D w) :
    ∃ i j k, (tick D)^[n] (init d w) = some (i,j,k,w) ∧
      i ≤ turns (D (d w,w)) ∧ j ≤ Batch.budget (D (d w,w)) ∧ k ≤ d w := by
  by_cases hc : n ≤ d w
  · exact ⟨_,_,_,first d D w hc,(Nat.sub_le _ _).trans (bound d D w h),Nat.zero_le _,hc⟩
  · have hh : ∃ t, t ≤ turns (D (d w,w)) ∧ n = d w+1+t := by
      unfold rounds at hn
      exact ⟨n-(d w+1),by omega,by omega⟩
    obtain ⟨t,ht,rfl⟩ := hh
    exact ⟨_,_,_,second d D w ht,Nat.sub_le _ _,Nat.pow_le_pow_right (by decide) ht,le_rfl⟩

theorem running (n : ℕ) (hn : n < rounds d D w) :
    stateCode ((tick D)^[n+1] (init d w)) ≠ [] := by
  obtain ⟨i,j,k,he,_⟩ := trajectory d D w h hn
  rw [he,stateCode,encSilentOption_some]
  simp

theorem room_le (n : ℕ) (hn : n ≤ rounds d D w) :
    (stateCode ((tick D)^[n] (init d w))).length ≤ room (fun v => D (d v,v)) w := by
  obtain ⟨i,j,k,he,hi,hj,hk⟩ := trajectory d D w h hn
  have hp : turns (D (d w,w)) < Batch.budget (D (d w,w)) := Nat.lt_two_pow_self
  have hb : (encNat i).length ≤ Batch.budget (D (d w,w)) :=
    length_encNat_le_of_lt_two_pow ((hi.trans hp.le).trans_lt Nat.lt_two_pow_self)
  have := bound d D w h
  simp only [he,stateCode,registerCode,paddedCode,unaryCode,encSilentOption_some,List.length_cons,
    Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate,encBits_apply,room]
  omega

theorem time_bound (c b : ℕ) :
    c * (rounds d D w+1) * (room (fun v => D (d v,v)) w + (encBits w).length + 1)^b ≤
    limit (2709*(b+1)) b (c*2*16^b) (D (d w,w)) w.length := by
  refine le_trans (b := c*2 * (turns (D (d w,w))+1) * _) ?_
    (Credit.time_bound (fun v => D (d v,v)) w (c*2) b)
  rw [mul_assoc c 2]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  have := bound d D w h
  unfold rounds
  omega

theorem generate (hd : ComputableInPolyTime d encBits encNat)
    (hD : ComputableInPolyTime D unaryCode encNat)
    {g : Padded → Tape} (hg : ComputableInPolyTime g paddedCode encBits) :
    SingleCost (fun w => D (d w,w)) (fun w => g (Batch.budget (D (d w,w)),d w,w)) := by
  obtain ⟨c,b,hm⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init_time d hd) (tick_time D hD) (hg.comp read_time)
    (r := rounds d D) (l := room (fun w => D (d w,w)))
    (fun w => room_le d D w h) (fun w => running d D w h) (stops d D)
  have he : (fun w => (g ∘ read) ((tick D)^[rounds d D w] (init d w))) =
      fun w => g (Batch.budget (D (d w,w)),d w,w) := by
    funext w
    rw [last]
    rfl
  rw [he] at hm
  refine tidy (a := 2709*(b+1)) (b := b) (c := c*2*16^b)
    (hm.mono (fun w => time_bound d D w h c b) ?_)
  intro w
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c (Nat.succ_pos _))).trans
    (time_bound d D w h c b)

end Padding

end DSA.Batch.Fast
