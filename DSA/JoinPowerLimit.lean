/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGridOperation

@[expose] public section

namespace DSA.Join.Grid
open Finset
open scoped Classical
variable {a b q : ℕ} {c m δ : ℝ}


theorem squares (hc : 0 < c) (hd : 1/2 < δ) :
    ∃ q : ℕ, 6 ≤ q ∧ 1 ≤ (original q q).peak ∧
      c * ((original q q).peak:ℝ)^(1-δ) < opt (joined q q) - opt (original q q) := by
  let e := 2*δ-1
  have he : 0 < e := by unfold e;linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((6*c)^e⁻¹)
  let q := 6*(k+1)
  have hq : 6 ≤ q := by unfold q;omega
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl : (6*c)^e⁻¹ < (q:ℝ) :=
    hk.trans_le (by exact_mod_cast (show k ≤ q by unfold q;omega))
  have hg := Real.rpow_lt_rpow (by positivity) hl he
  rw [Real.rpow_inv_rpow (by positivity) he.ne'] at hg
  have hr := mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hp (2*(1-δ)))
  rw [← Real.rpow_add hp,show e + 2*(1-δ) = 1 by unfold e;ring,Real.rpow_one] at hr
  have hs : ((original q q).peak:ℝ) = (q:ℝ)^2 := by rw [(peaks ..).1];push_cast;ring
  refine ⟨q,hq,?_,lt_of_lt_of_le ?_ (square (by omega : 0 < q) (dvd_mul_right ..)).2.2⟩
  · rw [(peaks ..).1]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity : q*q ≠ 0)
  rw [hs,← Real.rpow_natCast_mul hp.le]
  norm_num
  linarith

/-- Neither unrestricted local law can save a power greater than one half.
The examples have ratio parameter one and operation size two respectively. -/
theorem powerlimit (hc : 0 < c) (hd : 1/2 < δ) (m : ℝ) :
    ¬BatchPair.PairTarget c m δ ∧ ¬BatchPair.IntegerTarget c m δ := by
  constructor
  · intro h
    obtain ⟨q,_,hp,hl⟩ := squares hc hd
    apply hl.not_ge
    simpa using h (pairOperation q q) hp
  · intro h
    have hu : 0 < c * (2:ℝ)^m := by positivity
    obtain ⟨q,hq,hp,hl⟩ := squares hu hd
    apply hl.not_ge
    simpa using h (unitOperation (by omega : 0 < q) (by omega : 2 ≤ q)) hp

end DSA.Join.Grid
