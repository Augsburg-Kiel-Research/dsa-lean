/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchBudget

@[expose] public section

/-!
# The comparison benchmark

We quantify over all finite types of rectangles. A comparison exists
even when every small request goes to overflow. Neither attainment of
the infimum nor a rational comparison is needed.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] (p : Params) (X : Instance ι)

def small := univ.filter (fun i => X.height i ≤ p.u)

def values : Set ℝ := {x | ∃ (H Z : ℝ) (ρ : Type) (_ : Fintype ρ),
  Nonempty (Comparison X (small p X) p.W H Z ρ) ∧ x = H+Z}

noncomputable def benchmark := sInf (values p X)

theorem bounded : BddBelow (values p X) := by
  refine ⟨1,?_⟩
  rintro _ ⟨H,Z,ρ,I,⟨C⟩,rfl⟩
  exact C.height.trans (le_add_of_nonneg_right C.cost)

theorem available : (values p X).Nonempty := by
  obtain ⟨y,h⟩ := X.stacking
  let T := X.mass univ
  have ht : (X.mass univ) ≤ max 1 T := le_max_right _ _
  refine ⟨max 1 T+T,max 1 T,T,Fin 0,inferInstance,⟨?_⟩,rfl⟩
  refine {
    height := le_max_left _ _
    cost := h.nonneg
    windows := fun r => Fin.elim0 r
    width := fun r => Fin.elim0 r
    start := fun r => Fin.elim0 r
    wide := fun r => Fin.elim0 r
    valid := fun r => Fin.elim0 r
    apart := fun r => Fin.elim0 r
    address := y
    bounds := fun i _ => ⟨h.bottom i,(h.top i).trans ht⟩
    big := fun i _ j _ => h.sep i j
    free := fun _ _ r => Fin.elim0 r
    share := fun i _ => (X.height i:ℝ)
    portions := ⟨fun i _ _ => (X.height_pos i).le,fun i _ => by simp,fun _ _ r => Fin.elim0 r⟩
    rooms := fun r => Fin.elim0 r
    extra := fun _ => X.mass_mono (subset_univ _)
  }

theorem benchmark_le {H Z : ℝ} {ρ : Type} [Fintype ρ]
    (C : Comparison X (small p X) p.W H Z ρ) : benchmark p X ≤ H+Z :=
  csInf_le (bounded p X) ⟨H,Z,ρ,inferInstance,⟨C⟩,rfl⟩

theorem benchmark_bound {A : ℝ}
    (h : ∀ {H Z : ℝ} {ρ : Type} [Fintype ρ],
      Comparison X (small p X) p.W H Z ρ → A ≤ (1+(p.a:ℝ))*((1+3*p.a)*(H+Z))) :
    A ≤ (1+5*(p.a:ℝ))*benchmark p X := by
  have ha : 0 < (p.a:ℝ) := by exact_mod_cast p.pos
  have hu : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  apply le_csInf (available p X)
  rintro _ ⟨H,Z,ρ,I,⟨C⟩,rfl⟩
  rw [div_le_iff₀ (by positivity),mul_comm (H+Z)]
  apply (h C).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg (zero_le_one.trans C.height) C.cost)

end DSA.Batch
