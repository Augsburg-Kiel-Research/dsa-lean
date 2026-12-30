/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCompress

@[expose] public section

/-!
# Joining below the tiny threshold

The comparison uses the unjoined optimum. Non-tiny labels retain their
heights and lifetimes. Tiny labels use the new compressed layout. The
factor of eight in the precision reserves enough space to unpack it.
-/

namespace DSA.Join
open Parameters Reduction
open scoped Classical

variable {ι κ γ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {Y : Instance κ} {f : ι → κ} {D : ℕ} {ε s : ℚ}

theorem scaled_opt (X : Instance ι) {q : ℚ} (hq : 0 < q) :
    opt (X.scale q hq) = ↑q * opt X := by
  apply le_antisymm
  · obtain ⟨_,hy⟩ := opt_feasible X
    exact opt_le ⟨_,X.scale_fits hq hy⟩
  · obtain ⟨_,hy⟩ := opt_feasible (X.scale q hq)
    exact (le_div_iff₀' (by exact_mod_cast hq : (0:ℝ) < q)).mp
      (opt_le ⟨_,X.unscale_fits hq hy⟩)

namespace Formed
variable (h : Formed X Y f)

include h

theorem nominal (hs : Limited X Y f (tiny D)) (Z : Instance γ)
    {C : ℝ} (hc : (objects X D Z).Feasible C) : (objects Y D Z).Feasible C := by
  have he (j : ↥(rest Y D)) : X.height (h.pick j) = Y.height j := by
    have hg := hs (h.pick j)
    rw [h.pick_eq] at hg
    exact hg.resolve_right (not_le.mpr (mem_rest.mp j.property))
  let r := fun j : ↥(rest Y D) => (⟨h.pick j,
    mem_rest.mpr ((mem_rest.mp j.property).trans_eq (he j).symm)⟩ : ↥(rest X D))
  let g : Labels Y D γ → Labels X D γ := Sum.map r id
  have inj : Function.Injective g := by
    rintro (a|a) (b|b) hab <;> simp only [g,Sum.map_inl,Sum.map_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,id_eq] at hab ⊢
    · exact Subtype.ext (h.pick_injective (congrArg Subtype.val hab))
    · exact hab
  have ex : Sweep.Expansion (objects Y D Z) (objects X D Z) 1 g (fun _ => 0) := by
    refine ⟨zero_le_one,?_,?_,fun _ _ hn _ hg => (hn (inj hg)).elim⟩
    · rintro (j|j) t ht
      · apply (h.active _ _).mp
        rwa [h.pick_eq]
      · exact ht
    · rintro (j|j) <;> rw [zero_add,one_mul]
      · exact ⟨le_rfl,(he j).ge⟩
      · exact ⟨le_rfl,le_rfl⟩
  simpa using restore zero_lt_one ex hc

theorem at_one (hp : X.peak = 1) (he : 0 < ε)
    (hs : Limited X Y f (tiny (Sweep.D (ε/8)))) :
    opt Y ≤ (1+(ε:ℝ))*opt X := by
  let d := Sweep.D (ε/8)
  have hd := precision_large he
  have ht := tau_pos hd
  obtain ⟨γ,hγ,Z,hc⟩ := group hd ((h.peak.trans hp).le)
  obtain ⟨C,y,hy,ho⟩ := normalized_optimum he hp (h.compress_after hs hc)
  have hy' := h.nominal hs Z (C := C) ⟨y,hy⟩
  have he' : (1 + tau d) * (1 + ε/8) ≤ 1 + ε := by
    have h₁ : 1 ≤ Rounding.loss d := le_add_of_nonneg_right (by positivity)
    apply le_trans _ (ratio_bound he)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (show 0 ≤ 1 + tau d by positivity) h₁) (by positivity)
  have he'' : ((↑(1 + tau d : ℚ) : ℝ) * (1 + (ε:ℝ)/8)) ≤ 1 + (ε:ℝ) := by
    exact_mod_cast he'
  have hv := restore (show 0 < 1 + tau d by positivity) (expansion hc.layout.some hd) hy'
  refine (opt_le hv).trans ?_
  apply (mul_le_mul_of_nonneg_left (ho _ (opt_feasible X))
    (Rat.cast_nonneg.mpr (show 0 ≤ 1 + tau d by positivity))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he'' ((Rat.cast_nonneg.mpr X.peak_nonneg).trans (peak_le_opt X))

theorem at_accuracy (hp : 0 < X.peak) (he : 0 < ε)
    (hs : Limited X Y f s) (ht : s ≤ tiny (Sweep.D (ε/8)) * X.peak) :
    opt Y ≤ (1+(ε:ℝ))*opt X := by
  have hq := inv_pos.mpr hp
  have h1 : (X.scale X.peak⁻¹ hq).peak = 1 := by rw [X.scale_peak,inv_mul_cancel₀ hp.ne']
  have hb : Limited (X.scale X.peak⁻¹ hq) (Y.scale X.peak⁻¹ hq) f
      (tiny (Sweep.D (ε/8))) := by
    intro i
    rw [Instance.scale_height,Instance.scale_height]
    rcases hs i with hi|hi
    · exact Or.inl (congrArg _ hi)
    · exact Or.inr ((inv_mul_le_iff₀ hp).mpr (by rw [mul_comm]; exact hi.trans ht))
  have hr := (h.scale hq).at_one h1 he hb
  rw [scaled_opt Y,scaled_opt X,mul_left_comm (1 + (ε:ℝ))] at hr
  exact (mul_le_mul_iff_right₀ (Rat.cast_pos.mpr hq)).mp hr

end Formed
end DSA.Join
