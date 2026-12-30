/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TrialCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

@[expose] public section

/-!
# Generating a parameter-dependent tape bound

A binary parameter d suffices. The first loop multiplies a binary
accumulator A(d+1) times. The second loop doubles a unary accumulator
once for each unit in the result. The tape from which d was computed is
retained throughout. A fixed polynomial-time machine may then read both
the unary bound and the original tape.
-/

namespace DSA.Machine.Padding
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def pad (A d : ℕ) := 2 ^ single A d

abbrev Registers := ℕ × ℕ × ℕ × ℕ × Tape
abbrev State := Option Registers
abbrev registerCode := encProd encNat (encProd encNat (encProd encNat (encProd encUnary encBits)))
abbrev stateCode := encSilentOption registerCode

def init (A : ℕ) (d : Tape → ℕ) (w : Tape) : State :=
  some (A*(d w + 1),2*(d w + 1),1,0,w)

def advance (r : Registers) : State :=
  if r.2.2.2.1 = 0 then
    if r.1 = 0 then some (r.2.2.1,0,0,1,r.2.2.2.2)
    else some (r.1-1,r.2.1,r.2.2.1*r.2.1,0,r.2.2.2.2)
  else
    if r.1 = 0 then none
    else some (r.1-1,0,0,r.2.2.2.1+r.2.2.2.1,r.2.2.2.2)

def tick (s : State) := advance (s.getD (0,0,0,0,[]))

def read (s : State) := (s.getD (0,0,0,0,[])).2.2.2

theorem init_time (A : ℕ) {d : Tape → ℕ} (hd : ComputableInPolyTime d encBits encNat) :
    ComputableInPolyTime (init A d) encBits stateCode := by
  unfold init
  fun_prop

theorem advance_time : ComputableInPolyTime advance registerCode stateCode := by
  have h₀ : ComputableInPolyTime (fun r : Registers => decide (r.2.2.2.1 = 0))
      registerCode encBool :=
    decide_eq' (encB := encUnary) (by fun_prop) (const _)
  have h₁ : ComputableInPolyTime (fun r : Registers => decide (r.1 = 0))
      registerCode encBool :=
    decide_eq' (fst _ _) (const _)
  unfold advance
  refine ite_decide h₀ (ite_decide h₁ ?_ ?_) (ite_decide h₁ (const none) ?_)
  all_goals apply (optionSome registerCode).comp
  · fun_prop
  · fun_prop
  · have u : ComputableInPolyTime (fun r : Registers => r.2.2.2.1) registerCode encUnary := by fun_prop
    refine (binary_sub' (fst _ _) (const 1)).prod ((const 0).prod ((const 0).prod
      ((unary_add.comp (u.prod u)).prod ?_)))
    fun_prop

theorem tick_time : ComputableInPolyTime tick stateCode stateCode := by
  exact advance_time.comp (optionGetDWithInput id' (const _))

theorem read_time : ComputableInPolyTime read stateCode (encProd encUnary encBits) :=
  (optionGetDWithInput (encA := stateCode) (encB := registerCode) id' (const _)).snd'.snd'.snd'

variable (A : ℕ) (d : Tape → ℕ) (w : Tape)

def rounds (A : ℕ) (u : ℕ) := A*(u+1)+1+single A u

theorem first {n : ℕ} (hn : n ≤ A*(d w+1)) :
    tick^[n] (init A d w) =
      some (A*(d w+1)-n, 2*(d w+1), (2*(d w+1))^n, 0, w) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have hh : A*(d w+1)-n ≠ 0 := by omega
    simp [tick,advance,hh,pow_succ,Nat.sub_sub]

theorem second {n : ℕ} (hn : n ≤ single A (d w)) :
    tick^[A*(d w+1)+1+n] (init A d w) =
      some (single A (d w)-n,0,0,2^n,w) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,Function.iterate_succ_apply',first A d w le_rfl]
    simp [tick,advance,single]
  | succ n ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',ih (by omega)]
    have hh : single A (d w)-n ≠ 0 := by omega
    simp [tick,advance,hh,pow_succ,Nat.sub_sub,mul_two]

theorem last :
    tick^[rounds A (d w)] (init A d w) = some (0,0,0,pad A (d w),w) := by
  rw [rounds,second A d w le_rfl,Nat.sub_self,pad]

theorem stops :
    stateCode (tick^[rounds A (d w)+1] (init A d w)) = [] := by
  rw [Function.iterate_succ_apply',last]
  simp [tick,advance,pad,stateCode]

theorem exponent_le (A u : ℕ) : A*(u+1) ≤ single A u :=
  (Nat.lt_two_pow_self (n := A*(u+1))).le.trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ 2*(u+1)) _)

theorem base_le {A : ℕ} (hA : 0 < A) (u : ℕ) : 2*(u+1) ≤ single A u :=
  Nat.le_self_pow (by positivity) _

theorem pad_pos (A u : ℕ) : 0 < pad A u := Nat.pow_pos (by decide)

theorem single_le_pad (A u : ℕ) : single A u ≤ pad A u := Nat.lt_two_pow_self.le

theorem trajectory {A n : ℕ} (hA : 0 < A) (hn : n ≤ rounds A (d w)) :
    ∃ i j k l, tick^[n] (init A d w) = some (i,j,k,l,w) ∧
      i ≤ single A (d w) ∧ j ≤ single A (d w) ∧ k ≤ single A (d w) ∧ l ≤ pad A (d w) := by
  by_cases hc : n ≤ A*(d w+1)
  · exact ⟨_,_,_,_,first A d w hc,(Nat.sub_le _ _).trans (exponent_le _ _),base_le hA _,
      Nat.pow_le_pow_right (by positivity) hc,Nat.zero_le _⟩
  · have hh : ∃ t, t ≤ single A (d w) ∧ n = A*(d w+1)+1+t := by
      unfold rounds at hn
      exact ⟨n-(A*(d w+1)+1),by omega,by omega⟩
    obtain ⟨t,ht,rfl⟩ := hh
    exact ⟨_,_,_,_,second A d w ht,Nat.sub_le _ _,Nat.zero_le _,Nat.zero_le _,
      Nat.pow_le_pow_right (by decide) ht⟩

def space (A : ℕ) (d : Tape → ℕ) (w : Tape) := 8*pad A (d w) + 5 + w.length

theorem space_bound {A : ℕ} (hA : 0 < A) (n : ℕ) (hn : n ≤ rounds A (d w)) :
    (stateCode (tick^[n] (init A d w))).length ≤ space A d w := by
  obtain ⟨i,j,k,l,he,hi,hj,hk,hl⟩ := trajectory d w hA hn
  have hh (i : ℕ) (hi : i ≤ single A (d w)) : (encNat i).length ≤ pad A (d w) :=
    length_encNat_le_of_lt_two_pow ((hi.trans (single_le_pad _ _)).trans_lt Nat.lt_two_pow_self)
  simp only [he,stateCode,registerCode,encSilentOption_some,List.length_cons,
    Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate,encBits_apply,space]
  have := hh i hi
  have := hh j hj
  have := hh k hk
  omega

theorem not_stopped {A : ℕ} (hA : 0 < A) (n : ℕ) (hn : n < rounds A (d w)) :
    stateCode (tick^[n+1] (init A d w)) ≠ [] := by
  obtain ⟨_,_,_,_,he,_⟩ := trajectory d w hA (Nat.succ_le_iff.mpr hn)
  rw [he,stateCode,encSilentOption_some]
  simp

theorem rounds_le (A u : ℕ) : rounds A u + 1 ≤ 4*pad A u := by
  unfold rounds
  have := exponent_le A u
  have := single_le_pad A u
  have := pad_pos A u
  omega

theorem space_le : space A d w + (encBits w).length + 1 ≤ 16*pad A (d w)*(w.length+1) := by
  have hh := pad_pos A (d w)
  have := Nat.le_mul_of_pos_left w.length hh
  rw [space,encBits_apply,mul_add,mul_one,mul_assoc]
  omega

theorem power_le (A u k : ℕ) : (pad A u)^k ≤ pad (A+k) u := by
  have he : k ≤ single k u := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (exponent_le _ _)
  rw [pad,pad,← pow_mul,single_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ he)

theorem time_bound (c b : ℕ) :
    c * (rounds A (d w) + 1) * (space A d w + (encBits w).length + 1)^b ≤
    budget (A+(b+1)) b (c*4*16^b) (d w) w.length := by
  calc
    _ ≤ c * (4*pad A (d w)) * (16*pad A (d w)*(w.length+1))^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (rounds_le _ _)) (Nat.pow_le_pow_left (space_le A d w) _)
    _ = c*4*16^b * ((pad A (d w))^(b+1) * (w.length+1)^b) := by rw [pow_succ, mul_pow, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (power_le _ _ _))

/-- Uniform parameter-dependent computation. The caller supplies only
the original tape. The counter, powers and padding are generated by
one fixed machine for all values of the parameter. -/
theorem generate {A : ℕ} (hA : 0 < A) {d : Tape → ℕ}
    (hd : ComputableInPolyTime d encBits encNat) {g : ℕ × Tape → Tape}
    (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    EPTASCost d (fun w => g (pad A (d w),w)) := by
  obtain ⟨c,b,hm⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init_time A hd) tick_time (hg.comp read_time) (r := fun w => rounds A (d w))
    (l := space A d) (fun w => space_bound d w hA) (fun w => not_stopped d w hA) (stops A d)
  have he : (fun w => (g ∘ read) (tick^[rounds A (d w)] (init A d w))) =
      fun w => g (pad A (d w),w) := by
    funext w
    rw [last]
    rfl
  rw [he] at hm
  refine ⟨A+(b+1), b, tidy (b := c*4*16^b) (hm.mono (fun w => time_bound A d w c b) ?_)⟩
  intro w
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c (Nat.succ_pos _))).trans
    (time_bound A d w c b)

end DSA.Machine.Padding
