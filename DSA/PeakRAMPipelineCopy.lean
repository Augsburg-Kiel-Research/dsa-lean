/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineEval
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Each transfer runs an ordinary fixed RAM program. The input bank
is read-only. Consecutive transfers write to the same sequential output
port. This lemma handles a subarray, charging each word at its own length. -/

variable {i n T : ℕ} {I : Input} {s : Frame 8}

def Q (T : ℕ) := T.size + 5

theorem small {x : ℕ} (hx : x ≤ T+1) : bits x ≤ Q T := by
  have hh := Nat.size_le_size hx
  have hp := Exact.sum T 1
  rw [nat_bits,nat_bits,nat_bits,show (1:ℕ).size = 1 by rfl] at hp
  rw [nat_bits,Q];omega

def stream : Block 8 := .loop ⟨.less,4,3⟩
  (.atom (.inputWord 5 4) ▷ .atom (.emit 5) ▷ .atom (.intBinary .add 4 4 1))

structure Reading (s : Frame 8) (i n : ℕ) : Prop where
  one : s.reg 1 = 1
  size : s.reg 3 = ↑(i+n:ℕ)
  index : s.reg 4 = ↑i

def window (I : Input) (i n : ℕ) := (I.toList.drop i).take n

def stepTime (T n : ℕ) (xs : List ℤ) := (n+1)*(6*Q T+12) + 4*volume xs

theorem stream_spec (h : Reading s i n) (hi : i+n ≤ I.size) (ht : I.size ≤ T) :
    ∃ t, Exec I stream s t (stepTime T n (window I i n)) ∧
      t.out.reverse = s.out.reverse ++ window I i n := by
  induction n generalizing s i with
  | zero =>
    have he : Test.eval (k:=8) ⟨.less,4,3⟩ s = false := by
      simp [Test.eval,h.index,h.size,compareInt]
    refine ⟨_,(Exec.done (a:=_) he).weaken ?_,by simp [window]⟩
    simp [Test.cost,h.index,h.size,stepTime,window,volume]
    have := small (show i ≤ T+1 by omega)
    omega
  | succ n ih =>
    have hj : i < I.size := by omega
    let a := s.put 5 I[i]
    let b := a.send I[i]
    let c := b.put 4 (↑(i+1:ℕ))
    have ha := Exec.read I s 5 4 i h.index hj
    have hb := Exec.emit I a 5
    rw [show a.reg 5 = I[i] by simp [a,Frame.put]] at hb
    have hc := Exec.binary I b .add 4 4 1 (by simp)
    rw [show b.reg 4 = (i:ℤ) by simp [a,b,Frame.send,Frame.put,Function.update,h.index],
      show b.reg 1 = 1 by simp [a,b,Frame.send,Frame.put,Function.update,h.one],
      show evaluateInt .add i 1 = ↑(i+1:ℕ) by simp [evaluateInt]] at hc
    have hr : Reading c (i+1) n := by
      constructor <;> simp [c,b,a,Frame.send,Frame.put,Function.update,h.one,h.size]
      ring
    obtain ⟨t,hh,ho⟩ := ih hr (by omega)
    have he : Test.eval (k:=8) ⟨.less,4,3⟩ s = true := by
      simp [Test.eval,h.index,h.size,compareInt]
    have hx : window I i (n+1) = I[i] :: window I (i+1) n := by
      unfold window
      rw [List.drop_eq_getElem_cons (by simpa using hj),List.take_succ_cons,Array.getElem_toList]
    refine ⟨_,(Exec.more he (ha.seq (hb.seq hc)) hh).weaken ?_,?_⟩
    · have h₁ := small (show i ≤ T+1 by omega)
      have h₂ := small (show i+1 ≤ T+1 by omega)
      have h₃ := small (show i+(n+1) ≤ T+1 by omega)
      have hv : volume (window I i (n+1)) = bits I[i]+volume (window I (i+1) n) := by
        rw [hx];rfl
      have hp : price .add i 1 = bits i + 2 + bits (i+1:ℕ) := by
        simp [price,evaluateInt,show bits 1 = 2 from rfl]
      rw [Test.cost,h.index,h.size,hp,stepTime,stepTime,hv,Nat.succ_mul (n+1)]
      omega
    rw [ho,hx]
    simp [c,b,a,Frame.send,Frame.put]

theorem stream_price (h : inputLength I ≤ T) (hi : i+n ≤ I.size) :
    stepTime T n (window I i n) ≤ 22*(T+1)*Q T := by
  have hs : I.size ≤ T := (Height.words_le I).trans h
  have he : volume (window I i n) ≤ T := (volume_take _ _).trans ((volume_drop _ _).trans h)
  have h₁ := Nat.mul_le_mul (show n+1 ≤ T+1 by omega)
    (show 6*Q T+12 ≤ 18*Q T by unfold Q;omega)
  have h₂ : T+1 ≤ (T+1)*Q T := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [mul_left_comm] at h₁
  rw [stepTime,mul_assoc 22]
  omega

end DSA.RAM.Peak.Pipeline.Bank
