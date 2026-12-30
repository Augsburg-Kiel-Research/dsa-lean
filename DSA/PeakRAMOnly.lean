/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMCost

@[expose] public section

namespace DSA.RAM.Peak
open Exact

/-! A peak-only specialization without any accuracy parameter.
This applies in particular to the chronological integer instance
before the exact optimizer. -/

open Block

variable {n H : ℕ} {e : Events n} {h : Fin n → ℕ} {X : Instance (Fin n)}

def zeroHeader : Header := ⟨0,0,0⟩
def peakInput (e : Events n) (h : Fin n → ℕ) := encodeInput (data e h zeroHeader)
def charge := 12*(8*limit)*16^3*penalty peakCode.program+1
def peakTime (n H : ℕ) := charge*(n+1)*(n.size+H.size+1)^3

theorem peak_room (hh : ∀ i, h i ≤ H) : Room h zeroHeader (allowance n H 0) := by
  have hs : ∑ i, h i ≤ n*H := by
    simpa using Finset.sum_le_card_nsmul Finset.univ h H (fun i _ => hh i)
  unfold allowance
  exact ⟨by omega,fun i => (hh i).trans (by omega),by omega,Nat.zero_le _,
    Nat.zero_le _,Nat.zero_le _⟩

theorem peak_cost_aux (p : ℕ) :
    (measureCost n+1)*tick (allowance n H 0)*p+1 ≤
      (12*(8*limit)*16^3*p+1)*(n+1)*(n.size+H.size+1)^3 := by
  have hh : measureCost n+1 ≤ 12*(n+1) := by unfold measureCost;omega
  have hc := Nat.mul_le_mul_right p (Nat.mul_le_mul hh (Nat.mul_le_mul_left (8*limit)
    (Nat.pow_le_pow_left (span_le n H 0) 3)))
  conv_rhs => rw [add_mul _ 1,add_mul,one_mul]
  apply Nat.add_le_add
  · apply hc.trans_eq
    rw [heightBits,zero_pow (by decide : 6 ≠ 0),add_zero]
    ring
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))

theorem peak_time : peakFuel (allowance n H 0) n ≤ peakTime n H :=
  peak_cost_aux (penalty peakCode.program)

theorem peak_only (u : e.Sorted X) (hi : X.Integral h) (hh : ∀ i, h i ≤ H) :
    let s := runFor peakCode.program (peakInput e h) (peakTime n H)
    s.status = .halted ∧ s.time ≤ peakTime n H ∧ result s = [↑⌈X.peak⌉₊] ∧
      ∀ i ≤ peakTime n H, footprint (runFor peakCode.program (peakInput e h) i) ≤ peakTime n H := by
  obtain ⟨hs,hc,he⟩ := peak_run u hi (peak_room hh)
  have ht := peak_time (n := n) (H := H)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le ht
  have ha : runFor peakCode.program (peakInput e h) (peakTime n H) =
      runFor peakCode.program (peakInput e h) (peakFuel (allowance n H 0) n) := by
    rw [hz,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor peakCode.program _ _).status ≠ _;simp [peakInput,hs]) _
  dsimp only
  rw [ha]
  refine ⟨hs,hc.trans ht,he,?_⟩
  intro i h
  exact (prefix_space _ _ h).trans (by rw [ha];exact hc.trans ht)

end DSA.RAM.Peak
