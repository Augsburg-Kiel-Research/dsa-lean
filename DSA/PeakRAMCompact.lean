/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMCost
public import DSA.NearBudget
public import DSA.ReductionTapeUnary

@[expose] public section

namespace DSA.RAM.Peak
open Exact

/-! The integer reduction at accuracy 1/(4d) uses precisely
D = 32768d. The three binary words needed by the scan are generated
from binary d in polynomial time in d. No grid list is supplied. -/

variable {n d : ℕ} {e : Events n} {X : Instance (Fin n)}

def precision (d : ℕ) := 32768*d

theorem precision_eq (d : ℕ) : Sweep.D (Near.quarter d / 8) = precision d := by
  have he : Near.quarter d / 8 = 1/(↑(32*d:ℕ):ℚ) := by
    rw [Near.quarter]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,Sweep.D,one_div,one_div,inv_inv,Nat.ceil_natCast]
  unfold precision
  ring

theorem large (hd : 0 < d) : 1024 ≤ precision d := by unfold precision;omega

theorem chronological (u : e.Sorted X) (d : ℕ) : e.Sorted (Near.compact X d) := by
  intro i j
  simpa only [Near.compact,Nat.cast_lt,Near.left_lt_right] using u i j

def work (d n : ℕ) := fixed*16^3*32768^23 * d^23 * (n+1)*(n.size+1)^3

theorem height_bound (n d : ℕ) (hd : 0 < d) :
    heightBits n (32*n*d) (precision d) ≤ 16*(precision d)^6*(n.size+1) := by
  have hp (x y : ℕ) : (x*y).size ≤ x.size+y.size+1 := by
    have := Exact.product x y
    rw [nat_bits,nat_bits,nat_bits] at this
    omega
  have h₁ := hp (32*n) d
  have h₂ := hp 32 n
  rw [show (32:ℕ).size = 6 by rfl] at h₂
  have hx : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have ha : d ≤ precision d := Nat.le_mul_of_pos_left _ (by decide : 0 < 32768)
  have hc : precision d ≤ precision d ^ 6 := Nat.le_self_pow (by decide) _
  have := Nat.mul_le_mul_right n.size (show 1 ≤ precision d ^ 6 by omega)
  rw [heightBits,mul_add,mul_assoc 16]
  omega

theorem time_le (n : ℕ) (hd : 0 < d) : time n (32*n*d) (precision d) ≤ work d n := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_bound n d hd) 3)).trans_eq ?_
  unfold work precision
  ring

theorem compact (u : e.Sorted X) [Nonempty (Fin n)] (hd : 0 < d) :
    Correct e (Near.size X d) (Near.compact X d) (Sweep.D (Near.quarter d / 8)) (work d n) := by
  rw [precision_eq]
  exact uniform (chronological u d) (Near.compact_integral X d) (large hd)
    (Near.size_le X d hd) (time_le n hd)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def parameters (d : ℕ) : ℕ × ℕ × ℕ :=
  let v := header (precision d)
  (v.D,v.tiny,v.levels)

abbrev configCode := encProd encNat (encProd encNat encNat)

theorem parameters_time : ComputableInPolyTime parameters encUnary configCode := by
  have hD : ComputableInPolyTime precision encUnary encUnary := unary_mul' (const 32768) id'
  exact (unary_to_binary.comp hD).prod
    ((Reduction.tinyDen_time hD).prod (unary_to_binary.comp (Machine.SweepTape.classes_time hD)))

theorem parameters_binary : Reduction.PolynomialCost parameters encNat configCode id := by
  have ht := parameters_time.comp (fst encUnary encNat)
  exact Reduction.Unary.generate (id' (encIn := encNat)) ht

end DSA.RAM.Peak
