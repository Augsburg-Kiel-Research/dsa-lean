/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.JoinHalves

@[expose] public section

/-!
# A single step with a large increase

A shortest remaining pair is eligible at each step. After at most
eight steps all pairs have been restored. The averaging argument
also works if some intermediate optima decrease.
-/

namespace DSA.Hardness.Joining.Halves
open Join Join.Copies Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {X : Instance ι}
    {tag : ι → κ} {init e g : κ → ℕ} (p : Halves X tag init)

include p

theorem advance (he : e ≤ init) (hn : e ≠ 0) :
    ∃ i g, Next X tag e g i := by
  have hh : (univ.filter fun i => 0 < e (tag i)).Nonempty := by
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
    have hu : 0 < e r := Nat.pos_of_ne_zero hr
    obtain ⟨i,rfl⟩ := p.used _ (hu.trans_le (he r))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image _ (each X tag e) hh
  have hp := (mem_filter.mp hi).2
  refine ⟨i,fun r => if r = tag i then e r - 1 else e r,⟨?_,?_⟩,
    fun j hj => hl _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  · simp [Nat.sub_add_cancel hp]
  · intro r hr
    simp [hr]

theorem large_step {A : ℝ} (ha : 0 < A) (he : e ≤ init)
    (gap : opt (refineBy X tag e) + ((∑ r, e r : ℕ):ℝ)*A ≤ opt X)
    (strict : opt (refineBy X tag e) < opt X) :
    ∃ e g i, e ≤ init ∧ Next X tag e g i ∧
      opt (refineBy X tag e) + A ≤ opt (refineBy X tag g) := by
  induction e using WellFounded.induction (measure (fun g : κ → ℕ => ∑ r, g r)).wf with
  | h e ih =>
  have hn : e ≠ 0 := by
    intro eq
    rw [eq,zero_opt] at strict
    exact (lt_irrefl _ strict)
  obtain ⟨i,g,hg⟩ := p.advance he hn
  by_cases ok : opt (refineBy X tag e) + A ≤ opt (refineBy X tag g)
  · exact ⟨e,g,i,he,hg,ok⟩
  have hl := hg.1.decrease
  apply ih g (show ∑ r, g r < ∑ r, e r by omega) (hg.1.le.trans he)
  · rw [hl,Nat.cast_add,Nat.cast_one] at gap
    linarith
  · rw [hl,Nat.cast_add,Nat.cast_one] at gap
    have : 0 ≤ ((∑ r, g r : ℕ):ℝ)*A := by positivity
    linarith

variable {i : ι}

omit [Fintype ι] in
theorem shortest (he : e ≤ init) (hs : Next X tag e g i) :
    3/2 ≤ each X tag e i ∧ each X tag e i ≤ 2 ∧ ∀ j, each X tag e i ≤ each X tag e j := by
  have pos := hs.1.drop
  have hb : e (tag i) ≤ 1 := (he (tag i)).trans (p.binary (tag i))
  have one : e (tag i) = 1 := by omega
  have high : each X tag e i ≤ 2 := by
    have hi := p.short i (lt_of_lt_of_le (by omega) (he _))
    rw [each,one,pow_one]
    linarith
  refine ⟨?_,high,fun j => ?_⟩
  · rw [each,one,pow_one]
    exact div_le_div_of_nonneg_right (p.minimum i) (by norm_num)
  · rcases Nat.eq_zero_or_pos (e (tag j)) with hj|hj
    · change _ ≤ X.height j / 2^e (tag j)
      rw [hj,pow_zero,div_one]
      exact high.trans ((by norm_num : (2:ℚ) ≤ 3).trans (p.minimum j))
    exact hs.2 j hj

theorem operation (he : e ≤ init)
    (hs : Next X tag e g i) :
    Operation (normalized X tag e (each_pos X tag e i))
      (normalized X tag g (each_pos X tag e i)) (hs.1.parent tag) (label tag g) (tag i) 1 := by
  have hx := each_pos X tag e i
  have hc := p.compatible
  refine ⟨(hs.1.formed X tag).scale (inv_pos.mpr hx),?_,?_,
    le_rfl,?_,?_,?_⟩
  · intro j k hq
    obtain ⟨hh,hg⟩ := Copies.compatible hc g j k hq
    exact ⟨congrArg (fun z => (each X tag e i)⁻¹*z) hh,hg⟩
  · intro j k hq
    obtain ⟨hh,hg⟩ := Copies.compatible hc e j k hq
    exact ⟨by rw [normalized,Instance.scale_height,Instance.scale_height,hh],hg⟩
  · intro j
    change 1/(1 : ℚ) ≤ (each X tag e i)⁻¹ * each X tag e j.1
    rw [div_one,← div_eq_inv_mul,one_le_div hx]
    exact (p.shortest he hs).2.2 _
  · intro j hj
    have hu := uniform hc e (i := j.1) (j := i) hj
    change (each X tag e i)⁻¹ * each X tag e j.1 = 1
    rw [hu,inv_mul_cancel₀ hx.ne']
  · exact hs.1.fiber_size tag

end DSA.Hardness.Joining.Halves
