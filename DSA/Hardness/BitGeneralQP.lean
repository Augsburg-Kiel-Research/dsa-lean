/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralQuasi
public import DSA.Hardness.BitComposition

@[expose] public section

/-!
# Quasipolynomial decision after the reduction

Only the exponents attained on actual calls are bounded here.
The resulting decision language can be pulled back along any
polynomial-time reduction by qp_reduction.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM Cslib.Complexity Filter Asymptotics
open TimeTransfer (denom power)

variable {α β γ : Type} {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → γ} {test : β × γ → Bool} {μ : α → ℕ} {ν : β → ℕ}
    {g : β → ℝ} {u : ℕ → ℝ} {A : Set α} {C : ℕ} {p : ℝ}

theorem qp_bound (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ x, g (r x) ≤ B * (logLength e x + 1 : ℝ)^p) : A ∈ QP e := by
  let h (L : ℕ) := B * (L+1 : ℝ)^p
  obtain ⟨c,d,dec⟩ := transfer (h := h) (μ := logLength e) hr hf ht he
    (fun x => (bound x).trans (le_abs_self _))
  have raw : DecidableInTimeO A e
      (fun x => (clock c d h (logLength e x) (e x).length : ℝ)) := dec
  obtain ⟨k,D,m,le⟩ := envelope_clock hb c d p
  exact mem_qp_iff.mpr ⟨k,D,m,raw.mono (2^m) (fun x => le _ _) (fun _ => by positivity)⟩

theorem qp_image (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (hp : 0 ≤ p) (h :
      (g ∘ r) =O[comap (logLength e) atTop] (fun x => (logLength e x : ℝ)^p)) : A ∈ QP e := by
  obtain ⟨_,hb,bound⟩ := image_bound hp h
  exact qp_bound hr hf ht he hb bound

theorem qp_denom (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out (u ∘ ν))
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (hs : ∀ x, ν (r x) = denom C (μ x)) (hμ : ComputableInPolyTime μ e encUnary)
    (hp : 0 ≤ p) (hu : u =O[atTop] power p) : A ∈ QP e := by
  obtain ⟨_,hb,bound⟩ := denom_bound hs hμ hp hu
  exact qp_bound hr hf ht he hb bound

end DSA.Hardness.Bit
