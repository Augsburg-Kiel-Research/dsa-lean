/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BruteRun

@[expose] public section

namespace DSA.Brute
open Machine Machine.SweepTape

/-! Explicit bounds on both exponents. The size estimate measures
the same binary rational and list encoding as the sweep algorithm. -/

open Parameters Turing.MultiTapeTM

def rate (d : ℕ) := d*(d.log2+1)
def jobs (d : ℕ) := countJobs (1024*d)

variable {d n : ℕ}

theorem log_lower (hd : 0 < d) : 2^(rate d + 1) ≤ jobs d := by
  let S := base (1024*d)
  have he : 1024 ≤ 1024*d := by omega
  have hs : 1024*d+3 ≤ S := base_large he
  have hp : 0 < S := by omega
  have h1 : 2^(d.log2+1) ≤ 2*S^49 := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _
      ((Nat.log2_self_le hd.ne').trans ((show d ≤ S by omega).trans
        (Nat.le_self_pow (by decide : 49 ≠ 0) _)))
  calc
    _ ≤ 2^((d.log2+1)*(d+1)) :=
      Nat.pow_le_pow_right (by decide) (by unfold rate; nlinarith)
    _ ≤ (2*S^49)^(d+1) := by rw [pow_mul];exact Nat.pow_le_pow_left h1 _
    _ ≤ (2*S^49)^(1024*d-1) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ ≤ Parameters.rows S * S^5 * (2*S^49)^(1024*d-1) :=
      Nat.le_mul_of_pos_left _ (by unfold Parameters.rows; positivity)
    _ ≤ jobs d := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)

theorem log_upper (hd : 0 < d) : jobs d ≤ 2^(3604480001*rate d) := by
  have hh : 1024 ≤ 1024*d := by omega
  have h : jobs d ≤ 2 * 2 ^ Parameters.bits (1024*d) :=
    (active hh).trans (Nat.mul_le_mul_left _ (tiny_le hh))
  rw [← pow_succ'] at h
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  have hg := bits_le hd
  unfold Rounding.span at hg
  have hx : d+1 ≤ 2*d := by omega
  have h0 := Nat.mul_le_mul_left (d.log2+1) (Nat.mul_le_mul_left 1802240000 hx)
  have hp : 0 < rate d := Nat.mul_pos hd (Nat.succ_pos _)
  unfold rate at *
  linarith

theorem factorial_lower (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ',Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem state_bound (hd : 0 < d) : 2^(2^rate d) ≤ (jobs d).factorial := by
  have h1 := log_lower hd
  rw [pow_succ] at h1
  have h2 : 0 < 2 ^ rate d := by positivity
  exact (factorial_lower (2^rate d)).trans (Nat.factorial_le (by omega))

theorem enough_jobs (hd : 0 < d) : d ≤ jobs d := by
  have hh : d ≤ rate d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact (hh.trans ((Nat.le_succ _).trans Nat.lt_two_pow_self.le)).trans (log_lower hd)

theorem integer_bits {x : ℕ} (h : x ≤ 3*n) :
    (encRat (x:ℚ)).length ≤ 2*n.log2+10 := by
  have hl : x.size ≤ n.log2+3 := Nat.size_le.mpr (by
    rw [show n.log2+3 = n.log2+1+2 by omega,pow_add _ (n.log2+1)]
    have := Nat.lt_log2_self (n := n)
    omega)
  rw [length_encRat]
  simp only [Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  rw [show (1:ℕ).size = 1 by decide]
  omega

theorem record_bits (r : Row) (hr : r ∈ Machine.rows (family n)) :
    (rowCode r).length ≤ 10*n.log2+52 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  have hh := i.isLt
  have h1 := integer_bits (n := n) (x := i.val+1) (by omega)
  have h2 := integer_bits (n := n) (x := 2*n+i.val+1) (by omega)
  have h3 := integer_bits (n := n) (x := 1) (by omega)
  push_cast at h1 h2 h3
  simp only [family,rowCode,Cslib.Encoding.length_encProd]
  omega

theorem length_input (hd : 0 < d) (hn : d ≤ n) :
    (input (1/d) (family n)).length ≤ n*(32*n.log2+160) := by
  have h := length_encList_le_mul rowCode (l := Machine.rows (family n)) (n := n)
    (by simp [Machine.rows]) record_bits
  have hh := (length_encRat_inv_le (d:ℚ)).trans
    (Nat.mul_le_mul_left 2 (integer_bits (n := n) (x := d) (by omega)))
  rw [input,dataCode,Cslib.Encoding.length_encProd]
  dsimp only
  rw [one_div]
  have hl := Nat.log2_le_self n
  linarith [Nat.zero_le (n*n.log2)]

theorem encoding_bound (hd : 0 < d) :
    (input (1/d) (family (jobs d))).length ≤ 2^(7208960010*rate d) := by
  have hp : 0 < rate d := Nat.mul_pos hd (Nat.succ_pos _)
  have hn := enough_jobs hd
  have h1 := log_upper hd
  have h2 := length_input hd hn
  have hh : 32*(jobs d).log2+160 ≤ 256*jobs d := by
    have := Nat.log2_le_self (jobs d)
    omega
  calc
    _ ≤ 2^(3604480001*rate d) * (256*2^(3604480001*rate d)) :=
      h2.trans (Nat.mul_le_mul h1 (hh.trans (Nat.mul_le_mul_left _ h1)))
    _ = 2^(3604480001*rate d+(8+3604480001*rate d)) := by
      rw [pow_add _ (3604480001*rate d),pow_add _ 8,show (2:ℕ)^8 = 256 by decide]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end DSA.Brute
