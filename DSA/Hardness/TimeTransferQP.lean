/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TimeTransferBounds

@[expose] public section

/-!
# Quasipolynomial time in the binary input length

The formula size and the formula bit length need only be polynomial
in the original bit length. Bounded formula sizes are handled explicitly,
so neither monotonicity nor a lower bound on the output size is needed.
-/

namespace DSA.Hardness.TimeTransfer

open Filter Asymptotics Finset
noncomputable section

/-- Resource inequalities for a polynomial-time reduction to SAT. -/
def ToSAT (V : ℕ → ℕ) (T : Time) : Prop :=
  ∃ r b q : ℕ, ∀ n, ∃ S l, S+2 ≤ (n+2)^r ∧ l+2 ≤ (n+2)^b ∧
    V n ≤ (T S l + 1)*(n+2)^q

def QP (V : ℕ → ℕ) : Prop :=
  ∃ p A : ℝ, 1 ≤ p ∧ 0 < A ∧ ∀ n, (V n : ℝ) ≤ (2:ℝ)^(A * quasi p (n+2))

variable {T U : Time} {V : ℕ → ℕ} {e : ℕ → ℝ} {C S n r : ℕ} {p : ℝ}

theorem lg_nonneg (S : ℕ) : 0 ≤ lg S := by
  by_cases h : S = 0
  · simp [lg,h]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ S by omega))) log_two_pos.le

theorem lg_poly (hs : S+2 ≤ (n+2)^r) : lg S ≤ (r:ℝ)*lg (n+2) := by
  by_cases zero : S = 0
  · rw [zero,lg,Nat.cast_zero,Real.log_zero,zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (lg_nonneg _)
  unfold lg
  rw [← mul_div_assoc,← Real.log_pow]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by
      exact_mod_cast (show S ≤ (n+2)^r by omega))) log_two_pos.le

theorem qp_uniform (he : e =O[atTop] quasi p) (hp : 0 ≤ p) (r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ S n : ℕ, S+2 ≤ (n+2)^r → |e S| ≤ A * quasi p (n+2) := by
  obtain ⟨K,hK,bound⟩ := he.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 bound.bound
  let M := ∑ i ∈ range N, |e i|
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
  let A := max (M+1) (K*(r:ℝ)^p)
  have ha : 0 < A := lt_of_lt_of_le (by positivity : 0 < M+1) (le_max_left _ _)
  refine ⟨A,ha,fun S n hs => ?_⟩
  have lgp := lg_one (S := n+2) (by omega)
  have q : 1 ≤ quasi p (n+2) := Real.one_le_rpow lgp hp
  by_cases hn : N ≤ S
  · have h := hN S hn
    rw [Real.norm_eq_abs,quasi,Real.norm_of_nonneg (Real.rpow_nonneg (lg_nonneg S) _)] at h
    calc
      _ ≤ K*(lg S)^p := h
      _ ≤ K*((r:ℝ)*lg (n+2))^p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (lg_nonneg S) (lg_poly hs) hp) hK.le
      _ = K*(r:ℝ)^p * quasi p (n+2) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (lg_nonneg _),mul_assoc]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans q)
  · have small : |e S| ≤ M := single_le_sum (f := fun i => |e i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
    exact small.trans ((le_trans (le_add_of_nonneg_right zero_le_one)
      (le_max_left _ _)).trans (le_mul_of_one_le_right ha.le q))

theorem qp_absorb {z A : ℝ} (hs : 1 ≤ p) (h : z ≤ A * quasi p (n+2)) (k : ℕ) :
    (2:ℝ)^z * ((n:ℝ)+2)^k ≤ (2:ℝ)^((A+k)*quasi p (n+2)) := by
  have lgp := lg_one (S := n+2) (by omega)
  have lh : lg (n+2) ≤ quasi p (n+2) := by
    simpa only [Real.rpow_one,quasi] using Real.rpow_le_rpow_of_exponent_le lgp hs
  have eq : ((n:ℝ)+2)^k = (2:ℝ)^((k:ℝ)*lg (n+2)) := by
    rw [mul_comm (k:ℝ),Real.rpow_mul zero_le_two,exp_lg (by omega),Real.rpow_natCast]
    push_cast
    rfl
  rw [eq,← Real.rpow_add zero_lt_two,add_mul]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (add_le_add h (mul_le_mul_of_nonneg_left lh (Nat.cast_nonneg _)))

theorem ToSAT.qp (call : ToSAT V T) (hp : 1 ≤ p) (ht : BigTime T (quasi p)) : QP V := by
  obtain ⟨r,b,q,call⟩ := call
  obtain ⟨e,he,k,ht⟩ := ht
  obtain ⟨A,hA,h⟩ := qp_uniform he (zero_le_one.trans hp) r
  refine ⟨p,A+((b*k+1+q : ℕ):ℝ),hp,by positivity,fun n => ?_⟩
  obtain ⟨S,l,hs,hl,le⟩ := call n
  have cmp := Nat.cast_le (α := ℝ) |>.mpr le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at cmp
  refine le_trans ?_ (qp_absorb hp (h S n hs) (b*k+1+q))
  rw [pow_add,← mul_assoc]
  exact cmp.trans (mul_le_mul_of_nonneg_right (absorb hl (ht S l)) (by positivity))

theorem qp_transfer (reduce : ToSAT V T) (call : OneCall (denom C) T U)
    (hC : 0 < C) (hp : 1 ≤ p) (ht : BigTime U (power p)) : QP V :=
  reduce.qp hp (call.qp hC (zero_le_one.trans hp) ht)

end
end DSA.Hardness.TimeTransfer
