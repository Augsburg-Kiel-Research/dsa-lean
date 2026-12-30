/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactCombine

@[expose] public section

/-!
# A sufficient test for the faster search

The LP optimum is an infimum. Finiteness of the possible sets of
marked jobs makes the weak inequality in the sufficient test valid.
-/
namespace DSA.Batch
open Finset

variable {ι κ : Type} [Fintype ι] {p : Params} {X : Instance ι}

namespace Contact

theorem height (hw : Narrow p) {H : ℝ} (h : 1 ≤ H) :
    cap p H + extra p + p.a ≤ (1+5*(p.a:ℝ))*H := by
  have hh : (p.W:ℝ) ≤ p.a := Rat.cast_le.mpr hw.width
  unfold cap anchor extra
  nlinarith [error p,limit p]

theorem sufficient (hx : X.peak = 1) (hw : Narrow p) (h : optimum p X ≤ (p.a:ℝ)/3)
    {H : ℝ} (hh : X.Feasible H) : benchmark p X ≤ (1+5*(p.a:ℝ))*H := by
  obtain ⟨z,hz⟩ := hh
  have hH : 1 ≤ H := by simpa [hx] using hz.peak_le
  obtain ⟨m,hm⟩ := exceptions h
  obtain ⟨T⟩ := separate_medium hw hm
  exact (columns hz hH hm T).bound.trans (height hw hH)

end Contact

def Good (p : Params) (X : Instance ι) :=
  ∀ H, X.Feasible H → benchmark p X ≤ (1+5*(p.a:ℝ))*H

theorem of_good {A : ℚ} {y : ι → ℚ} (hg : Good p X)
    (hy : X.Fits (fun i => (y i:ℝ)) A) (ha : (A:ℝ) ≤ (1+5*(p.a:ℝ))*benchmark p X) :
    X.Approx ((1+5*(p.a:ℝ))^2) (fun i => (y i:ℝ)) A := by
  refine ⟨hy,fun H hh => ?_⟩
  rw [sq,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left (hg _ hh) (by linarith [Contact.error p]))

theorem ratio {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    (1+x/4)*(1+5*(x/128))^2 ≤ 1+x := by
  have hx2 := mul_nonneg hx (sub_nonneg.mpr h)
  have hx3 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)
  linarith

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Queues.contact (R : Queues X p κ) {xs : List ι} (hc : ∀ i, i ∈ xs)
    (hx : X.peak = 1) (hw : Contact.Narrow p) (h : Contact.optimum p X ≤ (p.a:ℝ)/3) :
    ∃ (A : ℚ) (y : ι → ℚ), R.search xs = some (A,y) ∧
      X.Approx (1+11*(p.a:ℝ)) (fun i => (y i:ℝ)) A := by
  obtain ⟨A,y,he,hy,ha⟩ := (R.search_spec hc hx.le).1
  have hg : Good p X := fun _ => Contact.sufficient hx hw h
  have hr := of_good hg hy ha
  refine ⟨A,y,he,hy,fun H hH => (hr.2 H hH).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith [Contact.error p,Contact.limit p])
    hH.choose_spec.nonneg

end DSA.Batch
