/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPlan

@[expose] public section

/-!
# The two unconditional bounds

Start with the unrounded optimal packing. The transport through
batches uses the old fractional comparison once. Applying the batch
placement theorem to the copies makes the second routing pass.
Finally apply the rounding factor, also on the untouched objects.
-/
namespace DSA.Join.BatchPair
open Finset Batch Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} (R : Queues X p κ)

theorem loss {a W H : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/100)
    (hh : 1 ≤ H) (hw : W ≤ a/4) :
    (1+a) * ((1+3*a)*((1+2*a)*((1+a)*H+W) + a*((1+a)*H+W))) ≤ (1+10*a)*H := by
  have hp := zero_le_one.trans hh
  have hu : (1+a)*H+W ≤ (1+5/4*a)*H := by nlinarith
  have hs : (1+2*a)*((1+a)*H+W) + a*((1+a)*H+W) ≤ (1+9/2*a)*H := by
    apply (add_le_add (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 1+2*a)) (mul_le_mul_of_nonneg_left hu ha)).trans
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp
  have ht := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+3*a)
  rw [← mul_assoc (1+3*a) (1+9/2*a)] at ht
  have hu' := ht.trans (mul_le_mul_of_nonneg_right
    (by nlinarith : (1+3*a)*(1+9/2*a) ≤ 1+8*a) hp)
  apply (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 1+a)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hp

omit [DecidableEq ι] in
theorem large {i : ι} (hi : i ∉ marked p X) :
    2*(p.W:ℝ) ≤ (p.a:ℝ)*X.height i := by
  have h := (div_lt_iff₀ p.pos).mp (lt_of_not_ge (mt mem.mpr hi) : cutoff p < X.height i)
  rw [mul_comm (X.height i)] at h
  exact_mod_cast h.le

theorem nominal_cost (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    opt (nominal R) ≤
      (1+3*(p.a:ℝ))*((1+2*(p.a:ℝ))*((1+(p.a:ℝ))*opt X + p.W)
        + (p.a:ℝ)*((1+(p.a:ℝ))*opt X + p.W)) := by
  have hh : 1 ≤ opt X := by simpa [hx] using peak_le_opt X
  have ha := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have ha' : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  have hw := Rat.cast_pos (K := ℝ) |>.mpr p.wp
  obtain ⟨_,hy⟩ := opt_feasible X
  obtain ⟨C⟩ := Transport.frame hy hh ha.le hw (marked p X) (fun _ => large)
  obtain ⟨D⟩ := Transport.promote R.family C.comparison (include_small (X := X) (p := p))
    ha.le ha' hw (by exact_mod_cast p.wl) (by exact_mod_cast p.qv R.bound)
  rw [objects_marked] at D
  have he (i) (hi : i ∉ marked p R.family.objects) : initial R (tag R i) = 0 := by
    simp [initial_eq R hc,hi]
  obtain ⟨E⟩ := copy_comparison D (nominal_small R hc) he
  let L : Queues (nominal R) p κ :=
    Queues.make (label (tag R) (initial R))
      (compatible_of_all (Copies.compatible (ordered R hc) (initial R))) R.bound
      univ.toList (nodup_toList _) (fun i => mem_toList.mpr (mem_univ i))
  have hs := L.placement E
  simpa using opt_le (restore zero_lt_one L.expansion hs)

theorem pair_lower (hc : Queue.Compatible X R.tag) (hx : X.peak = 1)
    (hm : 4/p.a ≤ (p.M:ℚ)) :
    opt (lower R) / (1+10*(p.a:ℝ)) ≤ opt X ∧ opt X ≤ opt (upper R) := by
  have ha := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have ha' : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  have hh : 1 ≤ opt X := by simpa [hx] using peak_le_opt X
  have hw : p.W ≤ p.a/4 := by
    rw [Params.W,div_le_div_iff₀ (Nat.cast_pos.mpr p.count) (by decide)]
    linarith [(div_le_iff₀ p.pos).mp hm]
  refine ⟨(div_le_iff₀' (by positivity)).mpr ?_,le_upper R⟩
  apply (rounded_cost R).trans
  apply (mul_le_mul_of_nonneg_left (nominal_cost R hc hx) (by positivity)).trans
  exact loss ha.le ha' hh (by exact_mod_cast hw)

end DSA.Join.BatchPair
