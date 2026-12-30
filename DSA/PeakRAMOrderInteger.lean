/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderTime

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! The integer stream goes through a peak scan before exact search.
No optimal value or chronological permutation is provided by the caller.
The only feedback into the second sort is a single word, the peak. -/

variable {n K : ℕ} {S : Sheet n} {X : Instance (Fin n)} {h : Fin n → ℕ}

def withParameter (I : Input) (v : List ℤ) := ((I.toList.take 1 ++ v) ++ I.toList.drop 2).toArray

theorem replace_param (S : Sheet n) (p : ℕ) :
    withParameter S.input [↑p] = ({S with p} : Sheet n).input := by
  simp [withParameter,Sheet.input_eq]

def first (I : Input) (n K : ℕ) := runFor peakCode.program I (time peakCode.program n K 0)
def measure (I : Input) (n K : ℕ) := runFor Peak.peakCode.program (result (first I n K)).toArray
  (peakTime n K)
def second (I : Input) (n K : ℕ) := runFor exactCode.program
  (withParameter I (result (measure I n K))) (time exactCode.program n K 0)
def optimize (I : Input) (n K : ℕ) := runFor Exact.program (result (second I n K)).toArray
  (Exact.time K n)

def integerCost (n K : ℕ) :=
  time peakCode.program n K 0 + peakTime n K + time exactCode.program n K 0 + Exact.time K n

def integerConstant := coefficient peakCode.program + charge + coefficient exactCode.program +
  Exact.constant
def integerTime (n K : ℕ) := integerConstant * 2^(14*dim K)*(n+1)*(n.size+1)^4

theorem integer_cost (n K : ℕ) : integerCost n K ≤ integerTime n K := by
  have hp : K.size+1 ≤ 2^(dim K) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans Nat.lt_two_pow_self.le
  have hw : (n.size+K.size+1)^4 ≤ 2^(14*dim K)*(n.size+1)^4 := by
    have hh : n.size+K.size+1 ≤ (K.size+1)*(n.size+1) := by nlinarith
    apply (Nat.pow_le_pow_left (hh.trans (Nat.mul_le_mul_right _ hp)) _).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : (n.size+K.size+1)^3 ≤ (n.size+K.size+1)^4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have he : (n.size+1)^3 ≤ (n.size+1)^4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have a := Nat.mul_le_mul_left (coefficient peakCode.program * (n+1)) hw
  have b := Nat.mul_le_mul_left (charge * (n+1)) (hs.trans hw)
  have c := Nat.mul_le_mul_left (coefficient exactCode.program * (n+1)) hw
  have d := Nat.mul_le_mul_left (Exact.constant * 2^(14*dim K)*(n+1)) he
  simp only [integerTime,integerConstant,integerCost,time,peakTime,Exact.time,heightBits,
    zero_pow (by decide : 6 ≠ 0),add_zero,zero_add,mul_one]
  exact ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d)).trans_eq (by ring)

def Optimal (I : Input) (X : Instance (Fin n)) (K : ℕ) : Prop :=
  let a := first I n K
  let b := measure I n K
  let c := second I n K
  let d := optimize I n K
  a.status = .halted ∧ b.status = .halted ∧ c.status = .halted ∧ d.status = .halted ∧
  result b = [↑K] ∧ a.time + b.time + c.time + d.time ≤ integerTime n K ∧
  ∃ (y : Fin n → ℕ) (C : ℕ), result d = output y ∧ X.Optimal (fun i => (y i:ℝ)) C

theorem optimize_ranked (hi : X.Integral h) :
    Optimal (ranked X h 0).input X ⌈X.peak⌉₊ := by
  let K := ⌈X.peak⌉₊
  let I := (ranked X h 0).input
  have hk : X.peak ≤ K := Nat.le_ceil _
  have hh (i : Fin n) : h i ≤ K := by
    have := (X.height_le_peak i).trans hk
    rw [hi] at this
    exact_mod_cast this
  obtain ⟨ha,hta,_,e₁,he₁,h₁⟩ := sorted_peak X hh le_rfl
  have h₁' : (result (first I n K)).toArray = peakInput e₁ h := h₁
  have hm := Peak.peak_only he₁ hi hh
  rw [← h₁'] at hm
  obtain ⟨hb,htb,ho,_⟩ := hm
  have ho' : result (measure I n K) = [↑K] := ho
  have hfb : (ranked X h K).input = withParameter I (result (measure I n K)) := by
    rw [ho',replace_param];rfl
  have hc' := sorted_exact X hh le_rfl
  unfold Returns at hc'
  rw [hfb] at hc'
  obtain ⟨hc,htc,_,e₂,he₂,h₂⟩ := hc'
  have h₂' : (result (second I n K)).toArray = Exact.input e₂ h K := h₂
  have hd' := exact_integer_ram he₂ hi hk
  unfold Solves at hd'
  rw [← h₂'] at hd'
  obtain ⟨hd,htd,_,hy⟩ := hd'
  exact ⟨ha,hb,hc,hd,ho,((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hta htb) htc)
    htd)).trans (integer_cost n K),hy⟩

end DSA.RAM.Peak.Order
