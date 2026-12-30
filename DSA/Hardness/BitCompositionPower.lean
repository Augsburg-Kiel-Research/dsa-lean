/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitCompositionClock
public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime

@[expose] public section

/-!
# Postprocessing in power-exponential time

The exponent power stays fixed. The output of the solver may have
superpolynomial length, since a polynomial overhead in its running
time can instead change the coefficient in the exponent.
-/

namespace DSA.Hardness.Bit
open Cslib.Complexity Turing.MultiTapeTM

variable {α β γ : Type} {e : α ↪ List Bool} {out : β ↪ List Bool} {last : γ ↪ List Bool}
    {f : α → β} {g : β → γ} {test : α × β → Bool} {μ : α → ℕ} {p : ℝ}

theorem power_of_poly (h : ComputableInPolyTime f e out) :
    ComputableInPowerExpTime f e out μ p := by
  obtain ⟨d,hd⟩ := ComputableInExpTime.of_computableInPolyTime (μ := μ) h
  exact ⟨0,d,by simpa using hd⟩

theorem power_post (h : ComputableInPowerExpTime f e out μ p)
    (hg : ComputableInPolyTime g out last) :
    ComputableInPowerExpTime (g ∘ f) e last μ p := by
  obtain ⟨C,d,h⟩ := h
  obtain ⟨t,c,hf,ht⟩ := h.exists_computableInO
  obtain ⟨_,_,hcomp,hbound⟩ := poly_clock hf (rounded_clock ht) hg
  exact .of_polyBounded_time (C := C) (e := d) hcomp hbound

theorem power_decision (h : ComputableInPowerExpTime f e out μ p)
    (ht : ComputableInPolyTime test (encProd e out) encBool) :
    DecidableInPowerExpTime {x | test (x,f x) = true} e μ p := by
  have hid : ComputableInPowerExpTime id e e μ p := power_of_poly .id'
  obtain ⟨C,d,hd⟩ := power_post (hid.prod h) ht
  exact ⟨C,d,decidableInTimeO_iff_exists_computableInTimeO.mpr
    ⟨fun x => test (x,f x),fun _ => Iff.rfl,hd⟩⟩

end DSA.Hardness.Bit
