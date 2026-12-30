/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TimeTransferQP

@[expose] public section

/-!
# Transfer when the parameter is the peak itself

The image peak need not tend to infinity. In the logarithmic case we
bound the exponent separately on a fixed finite set of peaks.
-/

namespace DSA.Hardness.TimeTransfer

open Filter Asymptotics Finset
noncomputable section

variable {p a δ : ℝ} {K : ℕ → ℕ} {T U : Time}

/-- A polynomial in the binary logarithm, compared with any positive power. -/
theorem quasi_little (p : ℝ) (hδ : 0 < δ) : quasi p =o[atTop] power δ := by
  apply isLittleO_iff.mpr
  intro ε hε
  have pos := log_two_pos
  have h := (isLittleO_log_rpow_rpow_atTop p hδ).def
    (mul_pos hε (Real.rpow_pos_of_pos pos p))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop (1:ℕ)] with S h hS
  have nn : 0 ≤ Real.log (S:ℝ) := Real.log_nonneg (by exact_mod_cast hS)
  rw [quasi,lg,Real.div_rpow nn pos.le,Real.norm_of_nonneg
    (div_nonneg (Real.rpow_nonneg nn _) (Real.rpow_nonneg pos.le _)),power]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg nn _)] at h
  rw [div_le_iff₀ (Real.rpow_pos_of_pos pos _),mul_right_comm]
  exact h

theorem power_little_scaled (a : ℝ) (hδ : 0 < δ) :
    power (1-δ) =o[atTop] scaled a := by
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [(quasi_little a hδ).def hε,eventually_ge_atTop (2:ℕ)] with S h hS
  have sp : 0 < (S:ℝ) := Nat.cast_pos.mpr (by omega)
  have lp : 0 < quasi a S := Real.rpow_pos_of_pos (zero_lt_one.trans_le (lg_one hS)) _
  rw [Real.norm_of_nonneg lp.le,power,Real.norm_of_nonneg (Real.rpow_nonneg sp.le _)] at h
  rw [power,scaled,Real.norm_of_nonneg (Real.rpow_nonneg sp.le _),
    Real.norm_of_nonneg (div_nonneg sp.le lp.le),← mul_div_assoc,le_div_iff₀ lp]
  calc
    _ ≤ (S : ℝ)^(1-δ) * (ε*(S:ℝ)^δ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add sp,sub_add_cancel,Real.rpow_one]

def PeakBound (K : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ S : ℕ in atTop, 2 ≤ K S ∧ (K S : ℝ) ≤ A*S*quasi p S

theorem PeakBound.sh_est (bound : PeakBound K p) (hδ : 0 < δ) (hd : δ ≤ 1) :
    (power (1-δ) ∘ K) =O[atTop] power (1-δ/2) := by
  obtain ⟨A,hA,hK⟩ := bound
  have half : 0 < δ/2 := by positivity
  apply IsBigO.of_bound'
  filter_upwards [hK,(quasi_little p half).def (inv_pos.mpr hA),
    eventually_ge_atTop (2:ℕ)] with S h hq hS
  have sp : 1 ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have spos := zero_lt_one.trans_le sp
  have hl : 0 ≤ quasi p S := Real.rpow_nonneg (lg_nonneg S) _
  rw [Real.norm_of_nonneg hl,power,Real.norm_of_nonneg (Real.rpow_nonneg spos.le _)] at hq
  have le : (K S : ℝ) ≤ (S:ℝ)^((1:ℝ)+δ/2) := by
    refine h.2.trans ?_
    rw [Real.rpow_add spos,Real.rpow_one,mul_comm A,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hA).mp hq) spos.le
  rw [Function.comp_apply,power,power,Real.norm_of_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _),Real.norm_of_nonneg
    (Real.rpow_nonneg spos.le _)]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) le (sub_nonneg.mpr hd)).trans ?_
  rw [← Real.rpow_mul spos.le]
  exact Real.rpow_le_rpow_of_exponent_le sp (by nlinarith [sq_nonneg δ])

private theorem large_peak {S k : ℕ} {A : ℝ} (hA : 0 < A) (hs : 2 ≤ S)
    (ha : 0 ≤ p+a) (hk : (k : ℝ) ≤ A*S*quasi p S)
    (comp : lg S / 2 ≤ lg k) :
    scaled (p+a) k ≤ (A*2^(p+a))*scaled a S := by
  have lp := zero_lt_one.trans_le (lg_one hs)
  have lh : 0 < lg S / 2 := by positivity
  have lq : 0 < quasi (p+a) k := Real.rpow_pos_of_pos (lh.trans_le comp) _
  calc
    _ ≤ A*S*quasi p S / quasi (p+a) k :=
      div_le_div_of_nonneg_right hk lq.le
    _ ≤ A*S*quasi p S / (lg S / 2)^(p+a) := by
      unfold quasi
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow lh.le comp ha)
    _ = _ := by
      unfold scaled quasi
      rw [Real.div_rpow lp.le zero_le_two,Real.rpow_add lp]
      field_simp

private theorem small_peak {S k : ℕ} (hs : 2 ≤ S) (hk : 2 ≤ k)
    (ha : 0 ≤ p+a) (comp : lg k ≤ lg S / 2) :
    scaled (p+a) k ≤ power (1-1/2) S := by
  have lgk := lg_one hk
  calc
    _ ≤ (k:ℝ) := div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow lgk ha)
    _ = (2:ℝ)^lg k := (exp_lg (by omega)).symm
    _ ≤ (2:ℝ)^(lg S*(1-1/2)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = _ := by rw [Real.rpow_mul zero_le_two,exp_lg (by omega)]; rfl

theorem PeakBound.log_est (bound : PeakBound K p) (ha : 0 ≤ p+a) :
    (scaled (p+a) ∘ K) =O[atTop] scaled a := by
  obtain ⟨A,hA,hK⟩ := bound
  apply IsBigO.of_bound (max 1 (A*2^(p+a)))
  filter_upwards [hK,(power_little_scaled a (show 0 < (1:ℝ)/2 by positivity)).def
    zero_lt_one,eventually_ge_atTop (2:ℕ)] with S h hq hs
  have lp (k : ℕ) (u : ℝ) : 0 ≤ scaled u k :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (lg_nonneg _) _)
  rw [Function.comp_apply,Real.norm_of_nonneg (lp _ _),Real.norm_of_nonneg (lp _ _)]
  rcases le_total (lg S / 2) (lg (K S)) with large | small
  · exact (large_peak hA hs ha h.2 large).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (lp _ _))
  · rw [power,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (lp _ _)] at hq
    exact (small_peak hs h.1 ha small).trans
      (hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (lp _ _)))

theorem PeakBound.little {e : ℕ → ℝ} (bound : PeakBound K p) (ha : 0 ≤ p+a)
    (he : e =o[atTop] scaled (p+a)) : (e ∘ K) =o[atTop] scaled a := by
  obtain ⟨A,hA,h⟩ := (bound.log_est ha).exists_pos
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.def (div_pos hε hA))
  let M := ∑ k ∈ range N, |e k|
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
  have hc : (fun _ : ℕ => M) =o[atTop] scaled a := by
    simpa [power] using (power_little_scaled a zero_lt_one).const_mul_left M
  filter_upwards [h.bound,hc.def hε] with S hs hc'
  rw [Function.comp_apply] at hs ⊢
  by_cases hn : N ≤ K S
  · have le := (hN (K S) hn).trans (mul_le_mul_of_nonneg_left hs (div_pos hε hA).le)
    rwa [← mul_assoc,div_mul_cancel₀ _ hA.ne'] at le
  · rw [Real.norm_eq_abs]
    rw [Real.norm_of_nonneg hm] at hc'
    exact (show |e (K S)| ≤ M from single_le_sum (f := fun i => |e i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))).trans hc'

theorem PeakBound.big {e : ℕ → ℝ} (bound : PeakBound K p) (hδ : 0 < δ)
    (hd : δ ≤ 1) (he : e =O[atTop] power (1-δ)) :
    (e ∘ K) =O[atTop] power (1-δ/2) := by
  obtain ⟨A,hA,h⟩ := he.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.bound
  let M := ∑ k ∈ range N, |e k|
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨L,hl⟩ := (bound.sh_est hδ hd).bound
  apply IsBigO.of_bound (max (A*L) M)
  filter_upwards [hl,eventually_ge_atTop (1:ℕ)] with S hs hS
  rw [Function.comp_apply] at hs ⊢
  by_cases hn : N ≤ K S
  · have le := (hN (K S) hn).trans (mul_le_mul_of_nonneg_left hs hA.le)
    rw [← mul_assoc] at le
    exact le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have sp : 1 ≤ (S : ℝ) := by exact_mod_cast hS
    have pos : 1 ≤ power (1-δ/2) S := Real.one_le_rpow sp (by linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans pos)]
    have small : |e (K S)| ≤ M := single_le_sum (f := fun i => |e i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
    exact small.trans ((le_mul_of_one_le_right hm pos).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans pos)))

theorem OneCall.peak_sh (call : OneCall K T U) (bound : PeakBound K p)
    (hδ : 0 < δ) (hd : δ ≤ 1) (t : BigTime U (power (1-δ))) :
    BigTime T (power (1-δ/2)) := by
  obtain ⟨_,he,ht⟩ := t
  exact ⟨_,(bound.big hδ hd he).abs_left,call.bound ht⟩

theorem OneCall.peak_log (call : OneCall K T U) (bound : PeakBound K p)
    (ha : 0 ≤ p+a) (t : LittleTime U (scaled (p+a))) :
    LittleTime T (scaled a) := by
  obtain ⟨_,he,ht⟩ := t
  exact ⟨_,(bound.little ha he).abs_left,call.bound ht⟩

end
end DSA.Hardness.TimeTransfer
