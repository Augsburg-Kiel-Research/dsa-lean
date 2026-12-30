/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepParameter

/-!
# Generating a unary accuracy parameter

The first register is a binary countdown. The second accumulates the same
value in unary. The original data are retained until the polynomial-time
subroutine takes over. The loop analysis charges every iteration and
bounds the actual size of each intermediate state.
-/

@[expose] public section

namespace DSA.Reduction

open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def polyBound (c b d L : ℕ) := c * (d+1) * (4*d+4+2*L)^b

def PolynomialCost {α β : Type} (f : α → β) (A : α ↪ Tape) (B : β ↪ Tape)
    (d : α → ℕ) : Prop :=
  ∃ c b : ℕ, ComputableTidilyInTimeAndSpace f A B
    (fun x => polyBound c b (d x) (A x).length)
    (fun x => polyBound c b (d x) (A x).length)

namespace Unary

variable {α β : Type} {A : α ↪ Tape} {B : β ↪ Tape} {d : α → ℕ}

abbrev Registers (α : Type) := ℕ × ℕ × α
abbrev State (α : Type) := Option (Registers α)
abbrev registers (A : α ↪ Tape) := encProd encNat (encProd encUnary A)
abbrev code (A : α ↪ Tape) := encSilentOption (registers A)

def start (d : α → ℕ) (x : α) : State α := some (d x,0,x)

def advance (r : Registers α) : State α :=
  if r.1 = 0 then none else some (r.1-1,r.2.1+1,r.2.2)

theorem start_time (hd : ComputableInPolyTime d A encNat) :
    ComputableInPolyTime (start d) A (code A) :=
  (optionSome (registers A)).comp (hd.prod ((const 0).prod id'))

theorem advance_time (A : α ↪ Tape) :
    ComputableInPolyTime advance (registers A) (code A) := by
  apply ite_decide (decide_eq' (fst _ _) (const 0)) (const none)
  apply (optionSome (registers A)).comp
  exact (binary_sub' (fst _ _) (const 1)).prod
    ((unary_succ.comp (snd _ _).fst').prod (snd _ _).snd')

variable [Inhabited α]

def tick (r : State α) := advance (r.getD default)

def read (r : State α) := (r.getD default).2

theorem tick_time (A : α ↪ Tape) : ComputableInPolyTime tick (code A) (code A) :=
  (advance_time A).comp (optionGetDWithInput id' (const default))

theorem read_time (A : α ↪ Tape) : ComputableInPolyTime read (code A) (encProd encUnary A) :=
  (optionGetDWithInput (encA := code A) (encB := registers A) id' (const default)).snd'

theorem trajectory (x : α) (n : ℕ) (hn : n ≤ d x) :
    tick^[n] (start d x) = some (d x - n,n,x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    simp [tick,advance,show d x - n ≠ 0 by omega,Nat.sub_sub]

def room (A : α ↪ Tape) (d : α → ℕ) (x : α) := 4*d x + 3 + (A x).length

theorem fits (A : α ↪ Tape) (x : α) (n : ℕ) (hn : n ≤ d x) :
    (code A (tick^[n] (start d x))).length ≤ room A d x := by
  have hb : (encNat (d x - n)).length ≤ d x :=
    length_encNat_le_of_lt_two_pow ((Nat.sub_le _ _).trans_lt Nat.lt_two_pow_self)
  simp only [trajectory x n hn,code,registers,encSilentOption_some,List.length_cons,
    Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate,room]
  omega

theorem running (A : α ↪ Tape) (x : α) (n : ℕ) (hn : n < d x) :
    code A (tick^[n+1] (start d x)) ≠ [] := by
  rw [trajectory x _ hn,code,encSilentOption_some]
  simp

theorem done (A : α ↪ Tape) (d : α → ℕ) (x : α) :
    code A (tick^[d x+1] (start d x)) = [] := by
  rw [Function.iterate_succ_apply',trajectory x _ le_rfl]
  simp [tick,advance,code]

theorem generate (hd : ComputableInPolyTime d A encNat)
    {g : ℕ × α → β} (hg : ComputableInPolyTime g (encProd encUnary A) B) :
    PolynomialCost (fun x => g (d x,x)) A B d := by
  obtain ⟨c,b,hm⟩ := exists_computableInTimeAndSpace_iterateWhile
    (start_time hd) (tick_time A) (hg.comp (read_time A)) (r := d) (l := room A d)
    (fits A) (running A) (done A d)
  have he : (fun x => (g ∘ read) (tick^[d x] (start d x))) = fun x => g (d x,x) := by
    funext x
    rw [trajectory x _ le_rfl]
    rfl
  rw [he] at hm
  have ht (x : α) : room A d x + (A x).length + 1 = 4*d x+4+2*(A x).length := by
    unfold room
    omega
  simp only [ht] at hm
  have hs (x : α) : c*(4*d x+4+2*(A x).length)^b ≤ polyBound c b (d x) (A x).length :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨k,hk⟩ := (hm.mono (t' := fun x => polyBound c b (d x) (A x).length)
    (fun _ => le_rfl) hs).exists_computableTidilyInTimeAndSpace
  have hp (x : α) : 1 ≤ (d x+1)*(4*d x+4+2*(A x).length)^b := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  refine ⟨(5+k)*c+k,b,hk.mono ?_ ?_⟩
  · intro x
    unfold polyBound
    nlinarith [Nat.mul_le_mul_left k (hp x),Nat.zero_le (k*c*(d x+1)*(4*d x+4+2*(A x).length)^b)]
  · intro x
    unfold polyBound
    nlinarith [Nat.mul_le_mul_left k (hp x),Nat.zero_le (c*(d x+1)*(4*d x+4+2*(A x).length)^b)]

end Unary

end DSA.Reduction
