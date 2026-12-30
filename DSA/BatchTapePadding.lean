/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeRowsTime
public import DSA.SweepPadding

@[expose] public section

namespace DSA.Batch.Code
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! A binary counter drives the doubling phase of the existing
padding machine. Here the number of doublings is only
2709 D (log₂ D + 1). The bound charges the complete run, including
cleanup and conversion from the binary input. -/

def limit (A b c D L : ℕ) := c * (2 ^ (A * D * (D.log2+1)) * (L+1)^b)

def SingleCost (d : Tape → ℕ) (f : Tape → Tape) : Prop :=
  ∃ A b c : ℕ, ComputableTidilyInTimeAndSpace f encBits encBits
    (fun w => limit A b c (d w) w.length) (fun w => limit A b c (d w) w.length)

namespace Credit

def turns (D : ℕ) := 2709 * D * (D.log2+1)
def start (d : Tape → ℕ) (w : Tape) : Padding.State := some (turns (d w),0,0,1,w)

theorem turns_time : ComputableInPolyTime turns encNat encNat :=
  binary_mul' (binary_mul' (const 2709) id')
    (unary_to_binary.comp (unary_succ.comp Boxing.log_time))

theorem start_time {d : Tape → ℕ} (hd : ComputableInPolyTime d encBits encNat) :
    ComputableInPolyTime (start d) encBits Padding.stateCode :=
  (optionSome Padding.registerCode).comp
    ((turns_time.comp hd).prod ((const 0).prod ((const 0).prod ((const 1).prod id'))))

variable (d : Tape → ℕ) (w : Tape)

theorem path {n : ℕ} (hn : n ≤ turns (d w)) :
    Padding.tick^[n] (start d w) = some (turns (d w)-n,0,0,2^n,w) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have hh : turns (d w)-n ≠ 0 := by omega
    simp [Padding.tick,Padding.advance,hh,pow_succ,Nat.sub_sub,mul_two]

theorem last :
    Padding.tick^[turns (d w)] (start d w) = some (0,0,0,Batch.budget (d w),w) := by
  rw [path d w le_rfl,Nat.sub_self]
  rfl

theorem done : Padding.stateCode (Padding.tick^[turns (d w)+1] (start d w)) = [] := by
  rw [Function.iterate_succ_apply',last]
  simp [Padding.tick,Padding.advance,Batch.budget,Padding.stateCode]

theorem running (n : ℕ) (hn : n < turns (d w)) :
    Padding.stateCode (Padding.tick^[n+1] (start d w)) ≠ [] := by
  rw [path d w hn,Padding.stateCode,encSilentOption_some]
  simp

def room (d : Tape → ℕ) (w : Tape) := 8 * Batch.budget (d w) + 5 + w.length

theorem room_le (n : ℕ) (hn : n ≤ turns (d w)) :
    (Padding.stateCode (Padding.tick^[n] (start d w))).length ≤ room d w := by
  have ha (m : ℕ) (hm : m ≤ turns (d w)) : (encNat m).length ≤ Batch.budget (d w) :=
    length_encNat_le_of_lt_two_pow ((hm.trans Nat.lt_two_pow_self.le).trans_lt Nat.lt_two_pow_self)
  have ht : 2^n ≤ Batch.budget (d w) := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have h₀ := ha 0 (Nat.zero_le _)
  have h₁ := ha _ (Nat.sub_le _ n)
  simp only [path d w hn,Padding.stateCode,Padding.registerCode,encSilentOption_some,List.length_cons,
    Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate,encBits_apply,room]
  omega

theorem total_room : room d w + (encBits w).length + 1 ≤ 16*Batch.budget (d w)*(w.length+1) := by
  have h : 0 < Batch.budget (d w) := Nat.pow_pos (by decide)
  have := Nat.le_mul_of_pos_left w.length h
  rw [room,encBits_apply,mul_add,mul_one,mul_assoc]
  omega

theorem time_bound (c b : ℕ) :
    c * (turns (d w) + 1) * (room d w + (encBits w).length + 1)^b ≤
    limit (2709*(b+1)) b (c*16^b) (d w) w.length := by
  have hp : turns (d w) + 1 ≤ Batch.budget (d w) := Nat.lt_two_pow_self
  have he : Batch.budget (d w) ^ (b+1) = 2 ^ (2709*(b+1) * d w * ((d w).log2+1)) := by
    rw [Batch.budget,← pow_mul]
    congr 1
    ring
  calc
    _ ≤ c * Batch.budget (d w) * (16 * Batch.budget (d w) * (w.length+1))^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (Nat.pow_le_pow_left (total_room d w) _)
    _ = _ := by
      rw [limit,← he,pow_succ,mul_pow,mul_pow]
      ring

theorem tidy {f : Tape → Tape} {d : Tape → ℕ} {a b c : ℕ}
    (h : ComputableInTimeAndSpace f encBits encBits
      (fun w => limit a b c (d w) w.length) (fun w => limit a b c (d w) w.length)) :
    SingleCost d f := by
  obtain ⟨k, hm⟩ := h.exists_computableTidilyInTimeAndSpace
  have pos (x : Tape) : 1 ≤ 2 ^ (a*d x*((d x).log2+1)) * (x.length+1)^b :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨a,b,(5+k)*c+k,hm.mono ?_ ?_⟩
  · intro x
    unfold limit
    generalize he : 2 ^ (a*d x*((d x).log2+1)) * (x.length+1)^b = m
    have hp := pos x
    rw [he] at hp
    nlinarith [Nat.zero_le (k*c*m),Nat.mul_le_mul_left k hp]
  · intro x
    unfold limit
    generalize he : 2 ^ (a*d x*((d x).log2+1)) * (x.length+1)^b = m
    have hp := pos x
    rw [he] at hp
    nlinarith [Nat.zero_le (c*m),Nat.mul_le_mul_left k hp]

theorem generate {d : Tape → ℕ} (hd : ComputableInPolyTime d encBits encNat)
    {g : ℕ × Tape → Tape} (hg : ComputableInPolyTime g (encProd encUnary encBits) encBits) :
    SingleCost d (fun w => g (Batch.budget (d w),w)) := by
  obtain ⟨c,b,hm⟩ := exists_computableInTimeAndSpace_iterateWhile
    (start_time hd) Padding.tick_time (hg.comp Padding.read_time)
    (r := fun w => turns (d w)) (l := room d) (room_le d) (running d) (done d)
  have he : (fun w => (g ∘ Padding.read) (Padding.tick^[turns (d w)] (start d w))) =
      fun w => g (Batch.budget (d w),w) := by
    funext w
    rw [last]
    rfl
  rw [he] at hm
  refine tidy (a := 2709*(b+1)) (b := b) (c := c*16^b)
    (hm.mono (fun w => time_bound d w c b) ?_)
  intro w
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c (Nat.succ_pos _))).trans
    (time_bound d w c b)

end Credit

end DSA.Batch.Code
