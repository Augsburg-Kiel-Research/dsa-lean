/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectExponent
public import DSA.SweepPadding

@[expose] public section

namespace DSA.Project.Code

/-! A binary multiplication loop, followed by a doubling loop,
generates enough unary scratch padding from q and d on the input.
This is the same transition as in DSA.Machine.Padding, with separate
parameters for the exponent multiplier and the base. -/

open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Machine.Padding (State tick advance stateCode registerCode read)

def limit (A b c q d L : ℕ) := c * (pad A q d * (L+1)^b)

def Time (q d : Tape → ℕ) (f : Tape → Tape) : Prop :=
  ∃ A b c : ℕ, ComputableTidilyInTimeAndSpace f encBits encBits
    (fun w => limit A b c (q w) (d w) w.length) (fun w => limit A b c (q w) (d w) w.length)

namespace Credit

def exponent (A q d : ℕ) := (2*q*d)^(A*q)
def rounds (A q d : ℕ) := A*q+1+exponent A q d
def init (A q d : ℕ) (w : Tape) : State := some (A*q,2*q*d,1,0,w)
def space (A q d : ℕ) (w : Tape) := 8*pad A q d + 5 + w.length

variable (A q d : ℕ) (w : Tape)

theorem first {n : ℕ} (hn : n ≤ A*q) :
    tick^[n] (init A q d w) =
      some (A*q-n, 2*q*d, (2*q*d)^n, 0, w) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have hh : A*q-n ≠ 0 := by omega
    simp [tick,advance,hh,pow_succ,Nat.sub_sub]

theorem second {n : ℕ} (hn : n ≤ exponent A q d) :
    tick^[A*q+1+n] (init A q d w) =
      some (exponent A q d-n,0,0,2^n,w) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,Function.iterate_succ_apply',first A q d w le_rfl]
    simp [tick,advance,exponent]
  | succ n ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',ih (by omega)]
    have hh : exponent A q d-n ≠ 0 := by omega
    simp [tick,advance,hh,pow_succ,Nat.sub_sub,mul_two]

theorem last :
    tick^[rounds A q d] (init A q d w) = some (0,0,0,pad A q d,w) := by
  rw [rounds,second A q d w le_rfl,Nat.sub_self,pad,exponent]

theorem stops :
    stateCode (tick^[rounds A q d+1] (init A q d w)) = [] := by
  rw [Function.iterate_succ_apply',last]
  simp [tick,advance,pad,stateCode]

variable {A q d} (hA : 0 < A) (hq : 0 < q) (hd : 0 < d)

include hq hd in
theorem base_le : 2 ≤ 2*q*d :=
  (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hd)

include hq hd in
theorem exponent_le (A : ℕ) : A*q ≤ exponent A q d :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (base_le hq hd) _)

theorem pad_pos (A q d : ℕ) : 0 < pad A q d := Nat.pow_pos (by decide)
theorem exponent_pad (A q d : ℕ) : exponent A q d ≤ pad A q d := Nat.lt_two_pow_self.le

include hA hq hd in
theorem trajectory {n : ℕ} (hn : n ≤ rounds A q d) :
    ∃ i j k l, tick^[n] (init A q d w) = some (i,j,k,l,w) ∧
      i ≤ exponent A q d ∧ j ≤ exponent A q d ∧ k ≤ exponent A q d ∧ l ≤ pad A q d := by
  by_cases hc : n ≤ A*q
  · exact ⟨_,_,_,_,first A q d w hc,(Nat.sub_le _ _).trans (exponent_le hq hd A),
      Nat.le_self_pow (Nat.mul_pos hA hq).ne' _,
      Nat.pow_le_pow_right (by positivity) hc,Nat.zero_le _⟩
  have hh : ∃ t, t ≤ exponent A q d ∧ n = A*q+1+t := by
    unfold rounds at hn
    exact ⟨n-(A*q+1),by omega,by omega⟩
  obtain ⟨t,ht,rfl⟩ := hh
  exact ⟨_,_,_,_,second A q d w ht,Nat.sub_le _ _,Nat.zero_le _,Nat.zero_le _,
    Nat.pow_le_pow_right (by decide) ht⟩

include hA hq hd in
theorem space_bound (n : ℕ) (hn : n ≤ rounds A q d) :
    (stateCode (tick^[n] (init A q d w))).length ≤ space A q d w := by
  obtain ⟨i,j,k,l,he,hi,hj,hk,hl⟩ := trajectory w hA hq hd hn
  have hh (i : ℕ) (hi : i ≤ exponent A q d) : (encNat i).length ≤ pad A q d :=
    length_encNat_le_of_lt_two_pow ((hi.trans (exponent_pad _ _ _)).trans_lt Nat.lt_two_pow_self)
  simp only [he,stateCode,registerCode,encSilentOption_some,List.length_cons,
    Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate,encBits_apply,space]
  have := hh i hi
  have := hh j hj
  have := hh k hk
  omega

include hA hq hd in
theorem not_stopped (n : ℕ) (hn : n < rounds A q d) :
    stateCode (tick^[n+1] (init A q d w)) ≠ [] := by
  obtain ⟨_,_,_,_,he,_⟩ := trajectory w hA hq hd (Nat.succ_le_iff.mpr hn)
  rw [he,stateCode,encSilentOption_some]
  simp

include hq hd in
theorem rounds_le (A : ℕ) : rounds A q d + 1 ≤ 4*pad A q d := by
  unfold rounds
  have := exponent_le hq hd A
  have := exponent_pad A q d
  have := pad_pos A q d
  omega

theorem space_le (A q d : ℕ) : space A q d w + (encBits w).length + 1 ≤
    16*pad A q d*(w.length+1) := by
  have hh := pad_pos A q d
  have := Nat.le_mul_of_pos_left w.length hh
  rw [space,encBits_apply,mul_add,mul_one,mul_assoc]
  omega

include hq hd in
theorem power_le (A k : ℕ) : (pad A q d)^k ≤ pad (A+k) q d := by
  have he : k ≤ (2*q*d)^(k*q) :=
    (Nat.le_mul_of_pos_right _ hq).trans (exponent_le hq hd k)
  rw [pad,pad,← pow_mul,add_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ he)

include hq hd in
theorem time_bound (A c b : ℕ) :
    c * (rounds A q d + 1) * (space A q d w + (encBits w).length + 1)^b ≤
    limit (A+(b+1)) b (c*4*16^b) q d w.length := by
  calc
    _ ≤ c * (4*pad A q d) * (16*pad A q d*(w.length+1))^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (rounds_le hq hd _))
        (Nat.pow_le_pow_left (space_le w _ _ _) _)
    _ = c*4*16^b * ((pad A q d)^(b+1) * (w.length+1)^b) := by
      rw [pow_succ,mul_pow,mul_pow]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (power_le hq hd _ _))

end Credit

namespace Credit

theorem tidy {f : Tape → Tape} {q d : Tape → ℕ} {a b c : ℕ}
    (h : ComputableInTimeAndSpace f encBits encBits
      (fun w => limit a b c (q w) (d w) w.length) (fun w => limit a b c (q w) (d w) w.length)) :
    Time q d f := by
  obtain ⟨k, hm⟩ := h.exists_computableTidilyInTimeAndSpace
  have pos (x : Tape) : 1 ≤ pad a (q x) (d x) * (x.length+1)^b :=
    Nat.mul_pos (pad_pos _ _ _) (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨a,b,(5+k)*c+k,hm.mono ?_ ?_⟩
  · intro x
    unfold limit
    generalize he : pad a (q x) (d x) * (x.length+1)^b = m
    have hp := pos x
    rw [he] at hp
    nlinarith [Nat.zero_le (k*c*m),Nat.mul_le_mul_left k hp]
  · intro x
    unfold limit
    generalize he : pad a (q x) (d x) * (x.length+1)^b = m
    have hp := pos x
    rw [he] at hp
    nlinarith [Nat.zero_le (c*m),Nat.mul_le_mul_left k hp]

theorem generate {A : ℕ} (hA : 0 < A) {q d : Tape → ℕ}
    (hq : ∀ w, 0 < q w) (hd : ∀ w, 0 < d w)
    (tq : ComputableInPolyTime q encBits encNat)
    (td : ComputableInPolyTime d encBits encNat)
    {g : ℕ × Tape → Tape} (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    Time q d (fun w => g (pad A (q w) (d w),w)) := by
  have start : ComputableInPolyTime (fun w => init A (q w) (d w) w) encBits stateCode := by
    unfold init
    fun_prop
  obtain ⟨c,b,hm⟩ := exists_computableInTimeAndSpace_iterateWhile
    start Padding.tick_time (hg.comp Padding.read_time)
    (r := fun w => rounds A (q w) (d w)) (l := fun w => space A (q w) (d w) w)
    (fun w => space_bound w hA (hq w) (hd w)) (fun w => not_stopped w hA (hq w) (hd w))
    (fun w => stops A (q w) (d w) w)
  have he : (fun w => (g ∘ read) (tick^[rounds A (q w) (d w)] (init A (q w) (d w) w))) =
      fun w => g (pad A (q w) (d w),w) := by
    funext w
    rw [last]
    rfl
  rw [he] at hm
  refine tidy (a := A+(b+1)) (b := b) (c := c*4*16^b)
    (hm.mono (fun w => time_bound w (hq w) (hd w) A c b) ?_)
  intro w
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c (Nat.succ_pos _))).trans
    (time_bound w (hq w) (hd w) A c b)

end Credit

end DSA.Project.Code
