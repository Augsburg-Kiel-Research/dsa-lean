/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralRates
import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Quasipolynomial bounds on the images of a bit reduction

The solver can use a large parameter on unrelated inputs. We need
only control the actual calls made by the reduction. Finite short
encodings, and separately the bounded values of a parameter, can
be included in a single uniform bound.
-/

namespace DSA.Hardness.Bit
open Turing.MultiTapeTM TimeTransfer Filter Asymptotics

variable {α β : Type} {e : α ↪ List Bool} {r : α → β} {μ : α → ℕ}
    {ν : β → ℕ} {u : ℕ → ℝ} {g : β → ℝ} {p : ℝ} {C : ℕ}

private theorem finite_short (e : α ↪ List Bool) (N : ℕ) :
    {x | logLength e x < N}.Finite := by
  let W (k : ℕ) := Set.range (fun b : Fin k → Bool => List.ofFn b)
  have short : (⋃ k ∈ Finset.range (2^N), W k).Finite :=
    (Finset.range (2^N)).finite_toSet.biUnion fun i _ => Set.finite_range _
  apply (short.preimage e.injective.injOn).subset
  intro x hx
  change Nat.log 2 (e x).length < N at hx
  have lt : (e x).length < 2^N :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (e x).length).trans_le
      (Nat.pow_le_pow_right (by decide) hx)
  exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr lt, (e x).get,List.ofFn_get _⟩

theorem image_bound (hp : 0 ≤ p) (h :
    (g ∘ r) =O[comap (logLength e) atTop] (fun x => (logLength e x : ℝ)^p)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, g (r x) ≤ B * (logLength e x + 1 : ℝ)^p := by
  obtain ⟨K,hK,b⟩ := h.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_comap.mp b.bound)
  obtain ⟨L,hL⟩ := ((finite_short e N).image (g ∘ r)).bddAbove
  have hm := hK.le.trans (le_max_left K L)
  refine ⟨max K L,hm,fun x => ?_⟩
  have h₁ : 1 ≤ (logLength e x + 1 : ℝ) :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  by_cases hx : N ≤ logLength e x
  · have cmp := hN _ hx x rfl
    simp only [Function.comp_apply,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p)] at cmp
    exact (le_abs_self _).trans (cmp.trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right zero_le_one) hp)
      (by positivity) hm))
  · have small : g (r x) ≤ L := hL ⟨x, Nat.lt_of_not_ge hx, rfl⟩
    exact small.trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right hm (Real.one_le_rpow h₁ hp)))

theorem denom_log (C : ℕ) (hμ : ComputableInPolyTime μ e encUnary) :
    ∃ c : ℕ, ∀ x, denom C (μ x) ≤ c * (logLength e x + 1) := by
  obtain ⟨c,hc⟩ := poly_log hμ
  refine ⟨C*(c+1),fun x => ?_⟩
  have hx := hc x
  simp only [logLength,encUnary_apply,List.length_replicate] at hx
  rw [denom,Nat.mul_assoc]
  refine Nat.mul_le_mul_left C ((Nat.clog_le_of_le_pow
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (μ x)).le).trans ?_)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  unfold logLength
  omega

theorem denom_bound (hs : ∀ x, ν (r x) = denom C (μ x))
    (hμ : ComputableInPolyTime μ e encUnary) (hp : 0 ≤ p) (hu : u =O[atTop] power p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, u (ν (r x)) ≤ B * (logLength e x + 1 : ℝ)^p := by
  obtain ⟨c,hc⟩ := denom_log C hμ
  obtain ⟨K,hK,b⟩ := hu.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp b.bound
  obtain ⟨L,hL⟩ := ((Finset.range N).finite_toSet.image u).bddAbove
  have hm : 0 ≤ max (K*(c:ℝ)^p) L := le_trans (by positivity) (le_max_left _ _)
  refine ⟨_,hm,fun x => ?_⟩
  have h₁ : 1 ≤ (logLength e x + 1 : ℝ) :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  by_cases hx : N ≤ ν (r x)
  · have cmp := hN _ hx
    rw [power, Real.norm_eq_abs, Real.norm_of_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) p)] at cmp
    have le : (ν (r x) : ℝ) ≤ c * (logLength e x + 1 : ℝ) := by
      rw [hs]
      exact_mod_cast hc x
    refine (le_abs_self _).trans (cmp.trans ?_)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) le hp) hK.le).trans ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have small : u (ν (r x)) ≤ L :=
      hL ⟨_,Finset.mem_range.mpr (Nat.lt_of_not_ge hx),rfl⟩
    exact small.trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right hm (Real.one_le_rpow h₁ hp)))

theorem envelope_clock {B : ℝ} (hb : 0 ≤ B) (c d : ℕ) (p : ℝ) :
    ∃ k C m : ℕ, ∀ L n : ℕ,
      (clock c d (fun j => B * (j+1 : ℝ)^p) L n : ℝ) ≤
        ((2^m : ℕ) : ℝ) * (2 ^ (C * (L+1 : ℝ)^(k : ℝ)) * (n+1 : ℝ)^m) + ((2^m : ℕ) : ℝ) := by
  obtain ⟨m,hm⟩ := clock_bound_exp c d (fun j => B * (j+1 : ℝ)^p)
  refine ⟨⌈p⌉₊,⌈(d:ℝ)*B⌉₊,m,fun L n => ?_⟩
  have cmp : (d:ℝ) * |B * (L+1 : ℝ)^p| ≤
      (⌈(d:ℝ)*B⌉₊ : ℝ) * (L+1 : ℝ)^(⌈p⌉₊ : ℝ) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ B * (L+1 : ℝ)^p), ← mul_assoc]
    exact mul_le_mul (Nat.le_ceil _) (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.le_ceil _)) (by positivity) (by positivity)
  have size : (n+2 : ℝ)^m ≤ ((2^m : ℕ) : ℝ) * (n+1 : ℝ)^m := by
    rw [Nat.cast_pow,Nat.cast_ofNat, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  refine (hm L n).trans (le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [mul_left_comm ((2^m : ℕ) : ℝ)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two cmp)
    size (by positivity) (by positivity)

end DSA.Hardness.Bit
