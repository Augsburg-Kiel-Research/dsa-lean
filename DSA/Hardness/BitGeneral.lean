/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

@[expose] public section

/-!
# Native finite-control machines with arbitrary exponents

The machine quantifiers of Exp and Decides are those of CSLib's
ComputableInTimeO and DecidableInTimeO. The time bound depends on
the actual instance. Encoding lengths bound both preprocessing and
postprocessing, even if the answer has superpolynomial length.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM TimeTransfer Filter Asymptotics

variable {α β γ : Type}

def Exp (f : β → γ) (mid : β ↪ List Bool) (out : γ ↪ List Bool) (g : β → ℝ) : Prop :=
  ∃ k c : ℕ, ∃ t s : β → ℕ,
    (∀ y, (t y : ℝ) ≤ c * (2^(g y) * ((mid y).length + 2 : ℝ)^k) + c) ∧
      ComputableInTimeAndSpace f mid out t s

def Decides (A : Set α) (e : α ↪ List Bool) (μ : α → ℕ) (T : Time) : Prop :=
  ∃ c : ℕ, ∃ t s : α → ℕ,
    (∀ x, (t x : ℝ) ≤ c * (T (μ x) (e x).length : ℝ) + c) ∧
      DecidableInTimeAndSpace A e t s

variable {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → γ} {test : β × γ → Bool} {μ : α → ℕ}
    {g : β → ℝ} {h rate : ℕ → ℝ} {A : Set α}

private theorem run_bound {k c : ℕ} {t : β → ℕ} {L : α → ℕ}
    (ht : ∀ y, (t y : ℝ) ≤ c * (2^(g y) * ((mid y).length + 2 : ℝ)^k) + c)
    (bound : ∀ x, g (r x) ≤ |h (μ x)|)
    (len : PolyBounded L (fun x => (mid (r x)).length))
    (fac : PolyBounded L (fun x => factor (h (μ x)))) :
    PolyBounded L (fun x => t (r x)) := by
  refine (((PolyBounded.const c).mul (fac.mul ((len.add (.const 2)).pow k))).add
    (.const c)).mono ?_
  intro x
  have cmp : (2:ℝ)^(g (r x)) ≤ (factor (h (μ x)) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (bound x)).trans (Nat.le_ceil _)
  have le : (t (r x) : ℝ) ≤ c * ((factor (h (μ x)) : ℝ) *
      ((mid (r x)).length + 2 : ℝ)^k) + c :=
    (ht _).trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cmp (by positivity)) (Nat.cast_nonneg _)) le_rfl)
  exact_mod_cast le

theorem transfer
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (bound : ∀ x, g (r x) ≤ |h (μ x)|) :
    ∃ c d : ℕ, Decides A e μ (clock c d h) := by
  let L (x : α) := budget (h (μ x)) (e x).length
  have hn : PolyBounded L (fun x => (e x).length) :=
    PolyBounded.self.mono (fun _ => length_le_budget _ _)
  have fac : PolyBounded L (fun x => factor (h (μ x))) :=
    PolyBounded.self.mono (fun _ => factor_le_budget _ _)
  obtain ⟨b,_,hred⟩ := hr.exists_degree
  obtain ⟨a,ha⟩ := hred.inO.length_le_time
  have prep := (hn.add (.const 1)).pow b
  have len : PolyBounded L (fun x => (mid (r x)).length) :=
    ((PolyBounded.const a).mul (prep.add (.const 1))).mono ha
  obtain ⟨k,c,t,s,htime,hm⟩ := hf
  have run := run_bound htime bound len fac
  obtain ⟨w,hs⟩ := hm.exists_space_linear
  have call : ComputableInOWithOutput f mid out t t :=
    .of_bounds hs (w+1) (fun _ => by nlinarith) (fun _ => by nlinarith)
      (fun y => by nlinarith [hm.length_le y])
  obtain ⟨u,v,⟨a,alg,_⟩,cost⟩ := poly_clock (hred.inO.prod (call.comp hred.inO))
    (prep.add (prep.add run)) ht
  obtain ⟨C,d,hcost⟩ := cost.exists_le
  refine ⟨C,d,a,_,_,?_,decidableInTimeAndSpace_iff.mpr ⟨_,alg,he⟩⟩
  intro x
  have hux : u x ≤ clock C d h (μ x) (e x).length := hcost x
  have hle := Nat.add_le_add_right (Nat.mul_le_mul_left a hux) a
  change ((a * (u x + 1) : ℕ) : ℝ) ≤ _
  rw [Nat.mul_add, Nat.mul_one]
  exact_mod_cast hle

theorem little_transfer
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (bound : ∀ x, g (r x) ≤ |h (μ x)|) (hl : h =o[atTop] rate) :
    ∃ T, Decides A e μ T ∧ LittleTime T rate := by
  obtain ⟨c,d,hd⟩ := transfer hr hf ht he bound
  exact ⟨_,hd,_,hl.abs_left.const_mul_left _,clock_bound_exp c d h⟩

theorem big_transfer
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, x ∈ A ↔ test (r x,f (r x)) = true)
    (bound : ∀ x, g (r x) ≤ |h (μ x)|) (hl : h =O[atTop] rate) :
    ∃ T, Decides A e μ T ∧ BigTime T rate := by
  obtain ⟨c,d,hd⟩ := transfer hr hf ht he bound
  exact ⟨_,hd,_,hl.abs_left.const_mul_left _,clock_bound_exp c d h⟩

end DSA.Hardness.Bit
