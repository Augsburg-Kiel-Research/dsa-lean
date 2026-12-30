/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineSpec
public import DSA.PeakRAMPipelineRate
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

variable {n d L l : ℕ}

def budget (p : Cmd) (n d : ℕ) :=
  timeBound p (ticks n d * Exact.tick (Init.bound n d))

def initRate := 6000 + 4000000^300
def kernelRate (p : Cmd) := initRate * (8*limit*3000000^3) * penalty p.program + 1
def rate (p : Cmd) := 2 + padRate + Order.constant + kernelRate p + Order.integerConstant + backRate

def allowance (p : Cmd) (n d l L : ℕ) :=
  L + 1 + Sorting.Padding.time l + Order.fullTime L d + budget p n d +
    Restore.searchTime n d + Restore.work n d (Init.bound n d)

theorem tick_width (h : n ≤ L) (hd : 0 < d) :
    (Init.bound n d).size+Init.q d+Init.rows d+2 ≤ 4000000*width L d := by
  obtain ⟨hq,hr⟩ := grid_bound hd
  have he := R_le L d
  have hh := span_bound h hd
  unfold Exact.span at hh
  omega

theorem init_le (_h : n ≤ L) (hd : 0 < d) :
    Init.cost n d ≤ 6000 * ((n+1)*width L d^300) := by
  have h₁ := (Nat.pow_le_pow_right (by omega : 0 < 32768*d) (by decide : 5 ≤ 6)).trans
    ((power_le hd).trans (R_le L d))
  have h₂ : width L d ≤ width L d ^ 300 := Nat.le_self_pow (by decide) _
  have h₃ : n+1 ≤ (n+1)*width L d ^ 300 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (width_pos L d))
  have h₄ : width L d^300 ≤ (n+1)*width L d ^ 300 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have := Init.cost_le n hd
  omega

theorem ticks_le (h : n ≤ L) (hd : 0 < d) :
    ticks n d ≤ initRate * ((n+1)*width L d^300) := by
  rw [ticks,initRate,add_mul 6000]
  apply Nat.add_le_add (init_le h hd)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tick_width h hd) 300)).trans_eq
  rw [mul_pow,mul_left_comm]

theorem tick_le (h : n ≤ L) (hd : 0 < d) :
    Exact.tick (Init.bound n d) ≤ 8*limit*3000000^3 * width L d ^ 3 := by
  apply (Nat.mul_le_mul_left (8*limit) (Nat.pow_le_pow_left (span_bound h hd) 3)).trans_eq
  rw [mul_pow,mul_assoc (8*limit)]

theorem budget_le (p : Cmd) (h : n ≤ L) (hd : 0 < d) :
    budget p n d ≤ kernelRate p * cap L d := by
  have he := Nat.mul_le_mul (ticks_le h hd) (tick_le h hd)
  rw [mul_mul_mul_comm,mul_assoc (n+1),← pow_add] at he
  have hu := he.trans (Nat.mul_le_mul_left _ (no_extra h (by decide) d))
  rw [budget,timeBound,kernelRate,add_mul,one_mul,mul_right_comm _ (penalty p.program)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hu) (cap_pos L d)

theorem allowance_le (p : Cmd) (h : n ≤ L) (hl : l ≤ L) (hd : 0 < d) :
    allowance p n d l L ≤ rate p * cap L d := by
  rw [allowance,rate,add_mul,add_mul,add_mul,add_mul,add_mul]
  have hi := (job_le (le_refl L) d).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hi (pad_le hl d)) (sort_le L hd))
      (budget_le p h hd)) (search_le h d)) (back_le h hd)

end DSA.RAM.Peak.Pipeline
