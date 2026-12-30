/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionAdmissible
public import DSA.ReductionTapeSpec

@[expose] public section

/-!
# Comparing one fixed, normalized instance with the original optimum

The optimal height is used only in the proof. The result holds for every
compression chosen before that height is known. In particular it applies
to the one computed by the tape machine.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Address

variable {ι γ : Type} [Fintype ι] [Fintype γ] {X : Instance ι} {D : ℕ} {H ε : ℚ}
    {T : Trial X D H} {g : Time.Ranked ι → Choice D} {a : ι → Choice D}
    {Y : Instance γ}

theorem scaled_fits (hc : Box.Compressed X (tau D) (small X D) Y)
    (hg : T.GridPlacement g a) (hh : 1 ≤ H) :
    (objects X D Y).Feasible (↑(scale D H * height D) : ℝ) := by
  let e := Fintype.equivFin (Labels X D γ)
  let : LinearOrder (Labels X D γ) := LinearOrder.lift' e e.injective
  obtain ⟨r,hr⟩ := scaled_admissible hc hg hh
  have ha := error_pos T.large
  have hD : (1 : ℚ) ≤ D := by exact_mod_cast (show 1 ≤ D by have := T.large; omega)
  have he := (error_le T.large).trans ((div_le_one (by linarith : (0:ℚ) < D)).mpr hD)
  have hp := Box.Algorithm.smallPack_spec (scaled T Y) ha he
  have hb := hr.glue (hr.pack_cells hp (fun i k d _ => layout_small T.large _ i k d)
    (fun d => (space ((number D).symm d)).le))
  exact ⟨_,(back T Y).restore hb⟩

theorem nominal_price (hε : 0 < ε) (hh : 1 ≤ H) :
    scale (Sweep.D ε) H * height (Sweep.D ε) ≤ (1+ε)*H := by
  have hd := degree_large hε
  have hθ := Sweep.theta_le hε
  have h₀ : 0 ≤ H := zero_le_one.trans hh
  have h₁ := (error_pos hd).le
  have h₂ : error (Sweep.D ε) ≤ Sweep.theta ε := error_le hd
  have hn : H ≤ (1+Sweep.theta ε)*H := le_mul_of_one_le_left h₀
    (le_add_of_nonneg_right (h₁.trans h₂))
  have hb := Sweep.reconstruction_bound h₁ h₂ hθ.1 (le_refl (0:ℚ))
    (by simpa using h₁) h₀ h₀ hn (le_refl _)
  rw [add_zero,mul_one] at hb
  simpa only [scale,enlargement,Rounding.ratio,height,overflow,Sweep.theta,← mul_div_assoc,mul_one] using
    hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right hθ.2 _) h₀)

theorem normalized_optimum (hε : 0 < ε) (hp : X.peak = 1)
    (hc : Box.Compressed X (tau (Sweep.D (ε/8))) (small X (Sweep.D (ε/8))) Y) :
    ∃ (C : ℝ) (y : Labels X (Sweep.D (ε/8)) γ → ℝ),
      (objects X (Sweep.D (ε/8)) Y).Fits y C ∧ ∀ H, X.Feasible H → C ≤ (1+(ε:ℝ)/8)*H := by
  classical
  obtain ⟨H,y,_,hy⟩ := X.rationalSearch_optimal
    (nodup_toList (univ : Finset ι)) (by simp)
  have hh : X.peak ≤ H := by exact_mod_cast hy.1.peak_le
  have h₁ := hp.ge.trans hh
  have he : 0 < ε/8 := by positivity
  have ht : Trial X (Sweep.D (ε/8)) H := ⟨degree_large he,zero_lt_one.trans_le h₁,hh⟩
  obtain ⟨g,a,hg⟩ := ranked_comparison X (ε/8) H ht ⟨_,hy.1⟩
  obtain ⟨z,hz⟩ := scaled_fits hc hg h₁
  refine ⟨_,z,hz,fun B hb => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hy.2 B hb) (by positivity : 0 ≤ 1+(ε:ℝ)/8))
  have h := Rat.cast_le (K := ℝ) |>.mpr (nominal_price he h₁)
  simpa only [Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using h

theorem nominal_comparison : NominalComparison := by
  intro n hn γ hγ X Y ε he _ hp hc
  exact normalized_optimum he hp hc

end DSA.Reduction
