/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRestore
public import DSA.RAMRoundCost

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

def routing (n : ℕ) :=
  timeBound (scatter ▷ writeBack)
    (48*(n+1)*(word n + 1)+3*(word n+3)*((3*(word n+3)).log2+1)^2)

theorem half_bound (n : ℕ) :
    halfCost n ≤ 3*(word n+3)*((3*(word n+3)).log2+1)^2 := by
  apply Round.div_price
  have hh : ((2*n:ℕ):ℤ)/2 = (n:ℤ) := by simp
  rw [hh,show bits 2 = 3 by rfl]
  have hw := le_word (n := n) (i := n) (by omega)
  unfold word at *
  omega

theorem data_le (h : ∀ i < n, bits (v i) ≤ word n) :
    dataBits n v ≤ n * word n := by
  unfold dataBits
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := range n) (f := fun i => bits (v i)) (g := fun _ => word n)
      (fun i hi => h i (mem_range.mp hi))

theorem fuel_le {w : ℕ → ℤ} (hv : ∀ i < n, bits (v i) ≤ word n)
    (hw : ∀ i < n, bits (w i) ≤ word n) :
    fuel n v w ≤ routing n := by
  unfold fuel routing timeBound
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul_right
  have h₁ := data_le hv
  have h₂ := data_le hw
  have h₃ := half_bound n
  unfold bound
  rw [mul_assoc 20,mul_assoc 48,add_mul,one_mul]
  simp only [mul_add,mul_one] at *
  omega

end DSA.RAM.Scatter
