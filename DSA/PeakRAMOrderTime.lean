/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderRun

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

variable {n B D N H w t : ℕ} {S : Sheet n} {X : Instance (Fin n)}

def budget (n H D : ℕ) := 128+24*n+H+2^(D^6)

theorem span_bound (n H D : ℕ) : Exact.span (budget n H D) ≤ 24*heightBits n H D := by
  have hs (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
    have := Exact.sum a b
    rw [nat_bits,nat_bits,nat_bits] at this
    omega
  have ha := hs (128+24*n+H) (2^(D^6))
  rw [Nat.size_pow] at ha
  have hb := hs (128+24*n) H
  have hc := hs 128 (24*n)
  rw [show (128:ℕ).size = 8 by rfl] at hc
  have hd := Exact.product 24 n
  rw [nat_bits,nat_bits,nat_bits,show (24:ℕ).size = 5 by rfl] at hd
  unfold Exact.span budget heightBits
  omega

def coefficient (p : Program) := 2500 * (8*limit) * 24^3 * penalty p + 1
def time (p : Program) (n H D : ℕ) :=
  coefficient p * (D+1) * (n+1) * (heightBits n H D)^4

theorem time_bound (c : Cmd) (hn : N ≤ 6*n+5) (hw : w ≤ 8) :
    timeBound c (cost n D N w * tick (budget n H D)) ≤ time c.program n H D := by
  have h : n.size+1 ≤ heightBits n H D := by unfold heightBits;omega
  have h₁ := (cost_bound (D := D) hn hw).trans (Nat.mul_le_mul_left _ h)
  have h₂ := Nat.mul_le_mul_left (8*limit) (Nat.pow_le_pow_left (span_bound n H D) 3)
  have h₃ := Nat.mul_le_mul_right (penalty c.program) (Nat.mul_le_mul h₁ h₂)
  unfold time coefficient timeBound
  conv_rhs => rw [add_mul _ 1,add_mul,add_mul,one_mul]
  apply Nat.add_le_add
  · apply h₃.trans_eq
    ring
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (Nat.pow_pos (Nat.succ_pos _))

def ranked (X : Instance (Fin n)) (h : Fin n → ℕ) (p : ℕ) : Sheet n :=
  ⟨Near.left X,Near.right X,h,p⟩

theorem ranked_correct (X : Instance (Fin n)) (h : Fin n → ℕ) (p : ℕ) :
    (ranked X h p).respective X := Near.left_lt_right X

theorem ranked_room {p : ℕ} {h : Fin n → ℕ} (X : Instance (Fin n)) (hh : ∀ i, h i ≤ H)
    (hp : p ≤ H+D) : Room (ranked X h p) (budget n H D) := by
  have hd := Nat.le_self_pow (by decide : 6 ≠ 0) D
  have hx : D^6 < 2^(D^6) := Nat.lt_two_pow_self
  unfold budget
  refine ⟨by omega,fun i => (hh i).trans (by omega),hp.trans (by omega),?_,Near.right_lt X⟩
  intro i
  exact ((Near.left_lt_right X i i).mpr (X.valid i)).trans (Near.right_lt X i)

theorem sorted_exact {K : ℕ} {h : Fin n → ℕ} (X : Instance (Fin n)) (hh : ∀ i, h i ≤ K)
    (ht : time exactCode.program n K 0 ≤ t) :
    Returns exactCode.program (ranked X h K) X (fun e => Exact.input e h K) t :=
  exact_run (ranked_room (D := 0) X hh le_rfl) (ranked_correct _ _ _)
    ((time_bound _ (by omega) (by decide)).trans ht)

theorem sorted_peak {h : Fin n → ℕ} (X : Instance (Fin n)) (hh : ∀ i, h i ≤ H)
    (ht : time peakCode.program n H 0 ≤ t) :
    Returns peakCode.program (ranked X h 0) X (fun e => peakInput e h) t :=
  peak_run (ranked_room (D := 0) X hh (Nat.zero_le _)) (ranked_correct _ _ _)
    (D := 0) rfl (by unfold budget;omega) ((time_bound _ (by omega) (by decide)).trans ht)

theorem sorted_compact {d : ℕ} (X : Instance (Fin n)) (hd : 0 < d)
    (ht : time peakCode.program n (32*n*d) (precision d) ≤ t) :
    Returns peakCode.program (ranked X (Near.size X d) d) X
      (fun e => input e (Near.size X d) (Sweep.D (Near.quarter d / 8))) t := by
  rw [precision_eq]
  have hp := large hd
  have h₁ := ranked_room (p := d) (D := precision d) X (Near.size_le X d hd)
    (by unfold precision;omega)
  have h₂ := peak_run h₁ (ranked_correct _ _ _) (D := precision d) rfl
    (by unfold budget;omega) ((time_bound _ (by omega) (by decide)).trans ht)
  rw [target,ite_eq_right (by omega)] at h₂
  exact h₂

end DSA.RAM.Peak.Order
