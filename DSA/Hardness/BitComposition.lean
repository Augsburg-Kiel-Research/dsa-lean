/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitCompositionPower

@[expose] public section

/-!
# Quasipolynomial-time decision and reduction

The decision class below is definitionally the union of native DTIME
classes used for CSLib's QP. Its function counterpart uses FTIME with
the same clocks. The logarithm of input length turns polynomial-time
reductions into reductions with linear parameter growth.
-/

namespace DSA.Hardness.Bit
open Cslib.Complexity Turing.MultiTapeTM

variable {α β : Type}

abbrev QP (e : α ↪ List Bool) : Set (Set α) :=
  ⋃ k : ℕ, DTIME e (fun n => 2^(Nat.log 2 n + 1)^k)

abbrev FQP (e : α ↪ List Bool) (out : β ↪ List Bool) : Set (α → β) :=
  ⋃ k : ℕ, FTIME e out (fun n => 2^(Nat.log 2 n + 1)^k)

variable {e : α ↪ List Bool} {out : β ↪ List Bool}
    {f : α → β} {test : α × β → Bool} {A : Set α} {B : Set β}

theorem mem_qp_iff :
    A ∈ QP e ↔ ∃ k : ℕ, DecidableInPowerExpTime A e (logLength e) k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    refine ⟨k,1,0,?_⟩
    simpa only [logLength, unit_clock] using mem_DTIME_iff_decidableInTimeO.mp hk
  · rintro ⟨k,C,d,h⟩
    refine Set.mem_iUnion.mpr ⟨C+d+(k+1), mem_DTIME_iff_decidableInTimeO.mpr ?_⟩
    exact h.mono (2^(C+d)) (fun x => clock_bound C d k (e x).length)
      (fun _ => Nat.cast_nonneg _)

theorem mem_fqp_iff :
    f ∈ FQP e out ↔ ∃ k : ℕ, ComputableInPowerExpTime f e out (logLength e) k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    refine ⟨k,1,0,?_⟩
    simpa only [logLength, unit_clock] using mem_FTIME_iff_computableInTimeO.mp hk
  · rintro ⟨k,C,d,h⟩
    refine Set.mem_iUnion.mpr ⟨C+d+(k+1), mem_FTIME_iff_computableInTimeO.mpr ?_⟩
    exact h.mono (2^(C+d)) (fun x => clock_bound C d k (e x).length)
      (fun _ => Nat.cast_nonneg _)

theorem qp_decision (h : f ∈ FQP e out)
    (ht : ComputableInPolyTime test (encProd e out) encBool) :
    {x | test (x,f x) = true} ∈ QP e := by
  obtain ⟨k,hk⟩ := mem_fqp_iff.mp h
  exact mem_qp_iff.mpr ⟨k,power_decision hk ht⟩

theorem qp_reduction (hr : ComputableInPolyTime f e out)
    (he : ∀ a, a ∈ A ↔ f a ∈ B) (h : B ∈ QP out) : A ∈ QP e := by
  obtain ⟨c,hc⟩ := poly_log hr
  obtain ⟨k,hk⟩ := mem_qp_iff.mp h
  exact mem_qp_iff.mpr ⟨k,hk.of_polyTime_linear_reduction hr he hc (Nat.cast_nonneg _)⟩

end DSA.Hardness.Bit
