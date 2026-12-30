/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneral

@[expose] public section

/-!
# Rates for accuracy denominators and variable peaks

The exponent is evaluated on actual reduction images. A peak may
vary among images of formulas of the same size, so for each size
we take a maximum over every possible peak in its bounded interval.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM TimeTransfer Filter Asymptotics Finset

variable {α β γ : Type} {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → γ} {test : β × γ → Bool} {μ : α → ℕ} {ν : β → ℕ}
    {u w : ℕ → ℝ} {A : Set α} {C : ℕ} {H : ℕ → ℕ} {p a δ : ℝ}
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out (u ∘ ν))
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)

section
variable (hs : ∀ x, ν (r x) = denom C (μ x)) (hC : 0 < C)
include hr hf ht he hs hC

theorem denom_little (ha : 0 ≤ a) (hu : u =o[atTop] parameter C a) :
    ∃ T, Decides A e μ T ∧ LittleTime T (scaled a) :=
  little_transfer hr hf ht he
    (fun x => by simp only [Function.comp_apply,hs]; exact le_abs_self _)
    ((hu.comp_tendsto (tends hC)).trans_isBigO (log_est hC ha))

theorem denom_superlog (ha : 0 ≤ a) (hw : ∀ c : ℝ, ∀ᶠ d : ℕ in atTop, c*lg d ≤ w d)
    (hu : u =O[atTop] doubleRate (fun d => (d : ℝ)/C - w d)) :
    ∃ T, Decides A e μ T ∧ LittleTime T (scaled a) :=
  denom_little hr hf ht he hs hC ha (hu.trans_isLittleO (superlog C a hw))

theorem denom_sh (hd : δ ≤ 1) (hu : u =O[atTop] shRate C δ) :
    ∃ T, Decides A e μ T ∧ BigTime T (power (1-δ)) :=
  big_transfer hr hf ht he
    (fun x => by simp only [Function.comp_apply,hs]; exact le_abs_self _)
    ((hu.comp_tendsto (tends hC)).trans (sh_est hC hd))

theorem denom_weak (hp : 0 < p) (hw : w =o[atTop] (fun n : ℕ => (n : ℝ)))
    (hu : u =O[atTop] doubleRate w) :
    ∃ T, Decides A e μ T ∧ BigTime T (power p) :=
  big_transfer hr hf ht he
    (fun x => by simp only [Function.comp_apply,hs]; exact le_abs_self _)
    ((hu.comp_tendsto (tends hC)).trans (weak_est hC hp hw))

end

section
variable (hs : ∀ x, 2 ≤ ν (r x) ∧ ν (r x) ≤ H (μ x)) (hH : PeakBound H p)
include hs hH

private theorem peak_majorant (u : ℕ → ℝ) :
    ∃ K : ℕ → ℕ, PeakBound K p ∧ ∀ x, u (ν (r x)) ≤ |u (K (μ x))| := by
  have pick (S : ℕ) : ∃ k ∈ Icc 2 (max 2 (H S)),
      ∀ j ∈ Icc 2 (max 2 (H S)), |u j| ≤ |u k| :=
    exists_max_image _ (fun j => |u j|) ⟨2,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩
  choose K lower upper using pick
  obtain ⟨c,hc,high⟩ := hH
  refine ⟨K,⟨c,hc,?_⟩,?_⟩
  · filter_upwards [high] with S hS
    obtain ⟨l,b⟩ := mem_Icc.mp (lower S)
    rw [max_eq_right hS.1] at b
    exact ⟨l,(Nat.cast_le.mpr b).trans hS.2⟩
  · intro x
    exact (le_abs_self _).trans (upper _ _ (mem_Icc.mpr
      ⟨(hs x).1,(hs x).2.trans (le_max_right _ _)⟩))

include hr hf ht he

theorem peak_little (ha : 0 ≤ p+a) (hu : u =o[atTop] scaled (p+a)) :
    ∃ T, Decides A e μ T ∧ LittleTime T (scaled a) := by
  obtain ⟨K,hK,b⟩ := peak_majorant hs hH u
  exact little_transfer (h := u ∘ K) hr hf ht he b (hK.little ha hu)

theorem peak_sh (hδ : 0 < δ) (hd : δ ≤ 1) (hu : u =O[atTop] power (1-δ)) :
    ∃ T, Decides A e μ T ∧ BigTime T (power (1-δ/2)) := by
  obtain ⟨K,hK,b⟩ := peak_majorant hs hH u
  exact big_transfer (h := u ∘ K) hr hf ht he b (hK.big hδ hd hu)

end
end DSA.Hardness.Bit
