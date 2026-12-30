/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMScan
public import DSA.ReductionRoundTape

@[expose] public section

namespace DSA.RAM.Peak
open Exact

/-! The grid comparison is an integer cross product. At the end
of iteration j the candidate is the integer ceiling at the index
selected by the manuscript recurrence on j levels. -/

open DSA.Parameters

def header (D : ℕ) : Header := ⟨D,tinyDen D (base D),classes D⟩

def up (x y : ℕ) := (x+y-1)/y

theorem up_le {x y : ℕ} (hy : 0 < y) : up x y ≤ x := by
  apply Nat.le_of_lt_succ
  rw [up,Nat.div_lt_iff_lt_mul hy,Nat.succ_mul]
  have := Nat.le_mul_of_pos_right x hy
  omega

theorem up_eq {x y : ℕ} (hy : 0 < y) : up x y = ⌈(x:ℚ)/y⌉₊ := by
  have hp : (0:ℚ) < y := Nat.cast_pos.mpr hy
  have hh (k : ℕ) : up x y ≤ k ↔ ⌈(x:ℚ)/y⌉₊ ≤ k := by
    rw [← Nat.lt_succ_iff,up,Nat.div_lt_iff_lt_mul hy,Nat.ceil_le,div_le_iff₀ hp,
      Nat.succ_mul,← Nat.cast_mul,Nat.cast_le]
    omega
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

def value (D j : ℕ) := up (D*(D+1)^j) (D^j)

def proposal (D P x j : ℕ) :=
  value D (Rounding.index (tiny D) (Rounding.ratio D) ((x:ℚ)/P) j)

def code (D P x : ℕ) := if x*(header D).tiny ≤ P then 0 else proposal D P x (classes D)

variable {D P x j : ℕ}

theorem D_pos (hd : 1024 ≤ D) : 0 < D := by omega

theorem den_pos (hd : 1024 ≤ D) : 0 < (header D).tiny :=
  Nat.pow_pos (precision_pos D ((D_pos hd).trans_le
    ((Nat.le_add_right D 3).trans (base_large hd))))

theorem value_le (hd : 1024 ≤ D) (j : ℕ) :
    value D j ≤ (D+1)^(j+1) := by
  rw [value,pow_succ']
  exact (up_le (Nat.pow_pos (D_pos hd))).trans (Nat.mul_le_mul_right _ (Nat.le_succ D))

theorem proposal_le (hd : 1024 ≤ D) (hj : j ≤ classes D) :
    proposal D P x j ≤ (D+1)^(classes D+1) :=
  (value_le hd _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.succ_le_succ ((Rounding.index_le ..).trans hj)))

theorem proposal_zero (D P x : ℕ) : proposal D P x 0 = D := by
  simp [proposal,Rounding.index,value,up]

theorem ratio_pow (hd : 1024 ≤ D) (j : ℕ) :
    Rounding.ratio D ^ j = (↑((D+1)^j:ℕ):ℚ)/(D^j:ℕ) := by
  have hp : (0:ℚ) < D := Nat.cast_pos.mpr (D_pos hd)
  rw [show Rounding.ratio D = ((D:ℚ)+1)/D by
    rw [Rounding.ratio,add_div,div_self hp.ne'],div_pow]
  push_cast
  rfl

theorem compare (hd : 1024 ≤ D) (hp : 0 < P) (x j : ℕ) :
    (x:ℚ)/P ≤ tiny D * Rounding.ratio D ^ j ↔
      x*(header D).tiny*D^j ≤ P*(D+1)^j := by
  have hv : (0:ℚ) < P := Nat.cast_pos.mpr hp
  have ht : (0:ℚ) < (header D).tiny := Nat.cast_pos.mpr (den_pos hd)
  have hh : (0:ℚ) < ↑(D^j:ℕ) := Nat.cast_pos.mpr (Nat.pow_pos (D_pos hd))
  rw [ratio_pow hd,show tiny D = 1/(↑(header D).tiny:ℚ) from rfl,div_mul_div_comm,
    one_mul,div_le_div_iff₀ hv (mul_pos ht hh),← mul_assoc,mul_comm _ (P:ℚ)]
  exact_mod_cast Iff.rfl

theorem proposal_succ (hd : 1024 ≤ D) (hp : 0 < P) (x j : ℕ) :
    proposal D P x (j+1) =
      if x*(header D).tiny*D^j ≤ P*(D+1)^j then proposal D P x j else value D (j+1) := by
  simp only [proposal,Rounding.index,compare hd hp]
  split <;> rfl

theorem proposal_eq (hd : 1024 ≤ D) (P x : ℕ) :
    proposal D P x (classes D) = Reduction.integerHeight D ((x:ℚ)/P) := by
  let k := Rounding.index (tiny D) (Rounding.ratio D) ((x:ℚ)/P) (classes D)
  change up (D*(D+1)^k) (D^k) = ⌈(tiny D * Rounding.ratio D ^ k)/(tiny D / D)⌉₊
  have ht := tiny_pos hd
  have hu : (0:ℚ) < D := Nat.cast_pos.mpr (D_pos hd)
  rw [up_eq (Nat.pow_pos (D_pos hd)),ratio_pow hd]
  congr 1
  push_cast
  field_simp

theorem code_eq (hd : 1024 ≤ D) (hp : 0 < P) (x : ℕ) :
    code D P x = if (x:ℚ)/P ≤ tiny D then 0 else Reduction.integerHeight D ((x:ℚ)/P) := by
  have hc := compare hd hp x 0
  simp only [pow_zero,mul_one] at hc
  simp only [code,hc,proposal_eq hd]

end DSA.RAM.Peak
