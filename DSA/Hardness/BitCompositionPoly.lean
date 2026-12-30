/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitCompositionBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

@[expose] public section

/-!
# Charging a polynomial-time comparison

The first machine writes its answer within its clock. A comparison
which is polynomial in the encoded answer length therefore costs
only a polynomial in that same clock, including for very long answers.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM

variable {α β γ : Type} {e : α ↪ List Bool} {out : β ↪ List Bool} {last : γ ↪ List Bool}
    {f : α → β} {g : β → γ} {budget t s : α → ℕ}

theorem poly_clock (hf : ComputableInOWithOutput f e out t s)
    (ht : PolyBounded budget t) (hg : ComputableInPolyTime g out last) :
    ∃ u v, ComputableInOWithOutput (g ∘ f) e last u v ∧ PolyBounded budget u := by
  obtain ⟨c,hc⟩ := hf.length_le_time
  have bound : PolyBounded budget (fun x => (out (f x)).length) :=
    ((PolyBounded.const c).mul (ht.add (.const 1))).mono hc
  obtain ⟨d,_,hg⟩ := hg.exists_degree
  exact ⟨_,_,hg.inO.comp hf,ht.add ((bound.add (.const 1)).pow d)⟩

def logLength (e : α ↪ List Bool) (x : α) := Nat.log 2 (e x).length

theorem poly_log (h : ComputableInPolyTime f e out) :
    ∃ c : ℕ, ∀ x, logLength out (f x) ≤ c * logLength e x + c := by
  obtain ⟨k,_,h⟩ := h.exists_degree
  obtain ⟨a,ha⟩ := h.inO.length_le_time
  have bound : PolyBounded (fun x => (e x).length) (fun x => (out (f x)).length) :=
    ((PolyBounded.const a).mul (((PolyBounded.self.add (.const 1)).pow k).add (.const 1))).mono ha
  obtain ⟨c,d,hc⟩ := bound.exists_le
  exact ⟨d+c, fun x => log_polynomial (hc x)⟩

end DSA.Hardness.Bit
