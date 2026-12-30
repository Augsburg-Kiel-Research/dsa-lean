/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearExact

@[expose] public section

/-!
# Number of extensions after the integer reduction

The reduction at reciprocal accuracy 4d needs only one exact sweep.
The bound is linear in the original number of requests.
-/
namespace DSA.Near

def factor (a d : ℕ) := 2 ^ (a * d * (d.log2 + 1))

theorem log_four {d : ℕ} (hd : 0 < d) : (4*d).log2 ≤ d.log2+2 := by
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (by positivity),Nat.succ_eq_add_one,show d.log2+2+1 = 2+(d.log2+1) by omega,pow_add]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide : 0 < 2^2)

theorem factor_le {K a d : ℕ} (hd : 0 < d)
    (h : (2*K).log2 ≤ a * (4*d) * ((4*d).log2+1)) :
    K ≤ factor (12*a+1) d := by
  have he := Nat.mul_le_mul_left (a*(4*d)) (show (4*d).log2+1 ≤ 3*(d.log2+1) by
    have := log_four hd
    omega)
  have hv : (2*K).log2+1 ≤ (12*a+1)*d*(d.log2+1) := by
    have hp : 1 ≤ d*(d.log2+1) := Nat.mul_pos hd (by omega)
    exact (Nat.add_le_add (h.trans he) hp).trans (le_of_eq (by ring))
  exact le_trans (by omega : K ≤ 2*K)
    (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hv))

theorem extensions {K a d m n : ℕ} (hd : 0 < d) (hk : K ≤ factor a d) (hm : m ≤ n) :
    (K^2+1) * (m * (K^2+1)^K) ≤ 2 ^ factor (2*a+2) d * n := by
  let R := factor a d
  have hr : 0 < R := Nat.pow_pos (by decide)
  have hp : K+1 ≤ 2^R := (Nat.succ_le_succ hk).trans Nat.lt_two_pow_self
  have hh : K^2+1 ≤ 2^(2*R) := by
    apply (show K^2+1 ≤ (K+1)^2 by nlinarith).trans
    rw [mul_comm 2 R,pow_mul]
    exact Nat.pow_le_pow_left hp _
  have hx : 2*R*(K+1) ≤ factor (2*a+2) d := by
    have hu : K+1 ≤ 2*R := (Nat.add_le_add hk hr).trans (by change R+R ≤ 2*R; omega)
    have h1 : 1 ≤ d*(d.log2+1) := Nat.mul_pos hd (by omega)
    have hd' : 2*R ≤ factor (a+1) d := by
      unfold R factor
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    apply (Nat.mul_le_mul hd' (hu.trans hd')).trans
    unfold factor
    rw [← pow_add]
    exact le_of_eq (by congr 1; ring)
  calc
    _ = (K^2+1)^(K+1)*m := by rw [pow_succ]; ring
    _ ≤ (2^(2*R))^(K+1)*n := Nat.mul_le_mul (Nat.pow_le_pow_left hh _) hm
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hx)

def quarter (d : ℕ) : ℚ := 1/(4*d)

theorem accuracy_quarter (d : ℕ) : Rounding.accuracy (quarter d) = 4*d := by
  rw [quarter,Rounding.accuracy,one_div,one_div,inv_inv,show 4*(d:ℚ) = ↑(4*d) by push_cast; rfl,Nat.ceil_natCast]

theorem quarter_le {ε : ℚ} (he : 0 < ε) {d : ℕ} (hd : 1/ε ≤ d) :
    0 < quarter d ∧ quarter d ≤ ε/4 := by
  have h : (0 : ℚ) < d := (one_div_pos.mpr he).trans_le hd
  refine ⟨by unfold quarter; positivity,?_⟩
  rw [quarter,div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ he).mp hd]

end DSA.Near
