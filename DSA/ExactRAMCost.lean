/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMRun
public import DSA.RAMCompare

@[expose] public section

namespace DSA.RAM.Exact

/-! Binary-address analysis. There are two state loops and two
slot loops per row. The count includes all initialization, reverse
lookup and output. A tick also covers the integer cost of arithmetic
on table offsets. -/

variable {S : Stream} {n K : ℕ}

def dim (K : ℕ) := (K+1)*(K.size+1)
def factor (K : ℕ) := 2 ^ (2*dim K)

theorem one_factor (K : ℕ) : 1 ≤ factor K := Nat.pow_pos (by decide)
theorem count_factor (K : ℕ) : K ≤ factor K := by
  have hh : K+1 ≤ dim K := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have := Nat.lt_two_pow_self (n := 2*dim K)
  unfold factor
  omega

theorem states_factor (K : ℕ) : states K ≤ factor K := by
  have hh : width K ≤ 2*(K.size+1) := by
    have := product K K
    rw [nat_bits,nat_bits] at this
    unfold width
    omega
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [dim,mul_left_comm 2]
  exact Nat.mul_le_mul_left _ hh

def coefficient (K z : ℕ) := 11*z^2*K^2 + 4*z^2*K + 9*z^2 + 6*z + 14*K + 16

theorem units_eq (S : Stream) (n : ℕ) :
    units S n = S.N*coefficient S.K (states S.K) + 2*states S.K + 5*n + 20 := by
  simp only [units,prepCost,solveCost,makeCost,selectCost,forwardCost,rowCost,cellCost,
    predCost,tryCost,verifyCost,outerCost,innerCost,minCost,descendCost,copyCost,printCost,
    Stream.rows,coefficient]
  ring

theorem coeff_le (K : ℕ) : coefficient K (states K) ≤ 60*factor K^4 := by
  let f := factor K
  have hp := one_factor K
  have hs : states K ≤ f := states_factor K
  have hk : K ≤ f := count_factor K
  have h : coefficient K (states K) ≤ coefficient f f := by unfold coefficient;gcongr
  apply h.trans
  change coefficient f f ≤ 60*f^4
  have hh (i : ℕ) (hi : i ≤ 4) : f^i ≤ f^4 := Nat.pow_le_pow_right hp hi
  unfold coefficient
  linarith [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide)]

theorem units_le (hn : S.N = 2*n) : units S n ≤ 160*factor S.K^4*(n+1) := by
  have hh : 1 ≤ factor S.K^4 := Nat.pow_pos (one_factor _)
  have hu : states S.K ≤ factor S.K^4 :=
    (states_factor S.K).trans (Nat.le_self_pow (by decide) _)
  rw [units_eq,hn]
  have hs := Nat.mul_le_mul_left (2*n) (coeff_le S.K)
  have h := Nat.mul_le_mul_right n hh
  linarith

theorem span_bound (hn : S.N = 2*n) :
    span (budget S.rows n) ≤ 16*factor S.K*(n.size+1) := by
  have hs (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
    have := sum a b
    rw [nat_bits,nat_bits,nat_bits] at this
    omega
  have hb (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul_right n.size (one_factor S.K)
  simp only [budget,span,Stream.rows,hn,two_mul]
  have ht := hs (S.K+(n+n)+n+states S.K) 1
  have hv := hs (S.K+(n+n)+n) (states S.K)
  have hx := hs (S.K+(n+n)) n
  have hy := hs S.K (n+n)
  have hz := hs n n
  have := (hb _).trans (states_factor S.K)
  have := (hb _).trans (count_factor S.K)
  have := hb 1
  have := one_factor S.K
  rw [mul_add,mul_assoc]
  omega

open Block

def constant := 160*(8*limit)*16^3*penalty code.program+1

def time (K n : ℕ) := constant * 2^(14*dim K) * (n+1) * (n.size+1)^3

theorem flatten (a b p f n s : ℕ)
    (ht : 1 ≤ f^7 * (n+1) * (s+1)^3)
    (hc : a*b*p ≤ 160*f^4*(n+1)*(8*limit*(16*f*(s+1))^3)*p) :
    a*b*p+1 ≤ (160*(8*limit)*16^3*p+1)*f^7*(n+1)*(s+1)^3 := by
  rw [add_mul,add_mul,add_mul,one_mul]
  apply Nat.add_le_add _ ht
  apply hc.trans_eq
  ring

set_option maxRecDepth 8192 in
theorem fuel_aux (p : ℕ) (hn : S.N = 2*n) :
    units S n * tick (budget S.rows n) * p + 1 ≤
    (160*(8*limit)*16^3*p+1)*2^(14*dim S.K)*(n+1)*(n.size+1)^3 := by
  have hf : factor S.K^7 = 2^(14*dim S.K) := by
    rw [factor,← pow_mul]
    congr 1
    ring
  have hc := Nat.mul_le_mul_right p
    (Nat.mul_le_mul (units_le hn) (Nat.mul_le_mul_left (8*limit)
      (Nat.pow_le_pow_left (span_bound hn) 3)))
  have ht : 1 ≤ factor S.K^7 * (n+1) * (n.size+1)^3 := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (one_factor _)) (Nat.succ_pos _))
      (Nat.pow_pos (Nat.succ_pos _))
  rw [← hf]
  exact flatten (units S n) (tick (budget S.rows n)) p _ _ _ ht hc

theorem fuel_le (hn : S.N = 2*n) : fuel S n ≤ time S.K n :=
  fuel_aux (penalty code.program) hn

end DSA.RAM.Exact
