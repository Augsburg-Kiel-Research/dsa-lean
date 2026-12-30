/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePay

@[expose] public section

/-!
# Weighted and ordinary two-slot sufficient conditions

A rational capacity between aH/16 and aH/8 suffices for packing
the set-aside requests, even when the reference packing is real.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


namespace Scale

variable [Fintype ι] {p : Params} {s b : ℕ} {q : Scale p s b}

theorem Picks.strip (k : q.Picks X y) (hy : X.Fits y H) (hH : 1 ≤ H) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ p.a*H/4 ∧ Nonempty (Strip X (univ \ k.retain) T) := by
  have ha := a_pos p
  have hp : 0 < (p.a:ℝ)*H := mul_pos ha (by linarith)
  obtain ⟨L,h₁,h₂⟩ := exists_rat_btwn (show (p.a:ℝ)*H/16 < p.a*H/8 by linarith)
  have he : (↑(1:ℚ):ℝ) = 1 := by norm_num
  refine ⟨(1+(↑(1:ℚ):ℝ))*L,by rw [he]; linarith, by rw [he]; linarith,?_⟩
  apply Batch.strip (a := 1) (by decide) le_rfl _ (fun t => (k.error hy hH t).trans h₁.le)
  intro i hi
  have hh := (k.deleted (mem_sdiff.mp hi).2).1.trans (q.fill_bound hH)
  have hr : 0 < (Box.rho 1:ℝ) := by exact_mod_cast Box.rho_pos (by decide : (0:ℚ) < 1)
  exact_mod_cast hh.trans (mul_le_mul_of_nonneg_left h₁.le hr.le)

theorem weighted (hy : X.Fits y H) (hH : 1 ≤ H) (h : q.Weighted X y) :
    benchmark p X ≤ (1+p.a)*H := by
  obtain ⟨k⟩ := q.picks hy h
  obtain ⟨T,ht,hu,⟨G⟩⟩ := k.strip hy hH
  have hh : 0 < H := by linarith
  have hp := a_pos p
  have hs : 0 ≤ step p s b := step_nonneg
  obtain ⟨c⟩ := pay hy hH (w_pos p) (by positivity) ht (by positivity)
    (k.paths hy hH) G (k.error hy hH)
  apply (Split.bound c).trans
  linarith [q.path_error hH,mul_pos hp hh]

theorem twoslots (hy : X.Fits y H) (hH : 1 ≤ H) (h : q.Two X y) :
    benchmark p X ≤ (1+p.a)*H :=
  weighted hy hH (h.weighted hy)

end Scale
end
end DSA.Batch.Change
