/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Source
public import DSA.Hardness.Recovery

@[expose] public section

/-!
# Transferring a formula gap through a storage test

The formula and its gap promise are inputs. From the storage side we
require a placement for a routing plan and the observation data of a
low integral packing. No matching gap is assumed.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V b m q P ℓ K L z S A : ℕ} {F : Formula M V} {v W : Fin 3 → Fin m → Fin q}
    {β : ℝ}

/-- Any bound P on the ratio between rows and clauses can be used. -/
noncomputable def fraction (β : ℝ) (P b : ℕ) : ℝ := β / (P * (max 1 (b/2) : ℕ) : ℝ)

theorem fraction_pos (hβ : 0 < β) (hp : 0 < P) (b : ℕ) :
    0 < fraction β P b := by
  have hb : 0 < max 1 (b/2) := by omega
  unfold fraction
  positivity

theorem Source.deficit (s : Source F b v W) (hp : 0 < P) (hm : m ≤ P*M)
    (hβ : 0 < β) (bad : ∀ a, β*M ≤ (F.violated a).card)
    (B : Finset (Fin m)) (hi : ∀ g, Set.InjOn (v g) ↑B) :
    fraction β P b * m ≤ ((q - B.card : ℕ) : ℝ) := by
  obtain ⟨a,ha⟩ := s.recover B hi
  have hb : 0 < max 1 (b/2) := by omega
  have h := (bad a).trans (Nat.cast_le.mpr ha)
  rw [Nat.cast_mul] at h
  rw [fraction, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    β*m ≤ β*(P*(M : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hβ.le
    _ = P*(β*M) := by ring
    _ ≤ P*(((max 1 (b/2) : ℕ) : ℝ) * ((q - B.card : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A polynomial clause bound suffices for the bound on the peak. -/
theorem polynomial_peak (hS : 2 ≤ S) (hM : M ≤ S^A) (hsize : m ≤ 63*M)
    (hm : 2 ≤ m) (hL : L = Nat.clog 2 m) (hK : K = (2*m-1) * (840*L)) :
    K ≤ S^(23+A+A) := by
  have hl : L ≤ m := hL.symm ▸ Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m)).le
  have hi := (peak_bounds hm hL hK).2.2.2.1
  have hs := hsize.trans (Nat.mul_le_mul_left 63 hM)
  calc
    K ≤ 1680*(63*S^A)*(63*S^A) :=
      hi.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (hl.trans hs))
    _ = (1680*63*63)*S^A*S^A := by ring
    _ ≤ S^23*S^A*S^A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (le_trans (by decide : 1680*63*63 ≤ 2^23) (Nat.pow_le_pow_left hS 23)))
    _ = _ := by rw [pow_add, pow_add]

variable {ι : Type} [Fintype ι] {I : Instance ι} {h : ι → ℕ}

/-- The two geometric properties needed of the timed storage instance. -/
structure Storage (I : Instance ι) (h : ι → ℕ) (v W : Fin 3 → Fin m → Fin q)
    (L z ℓ K : ℕ) : Prop where
  integral : I.Integral h
  peak : I.peak = K
  place : Plan v W 1 → I.Feasible K
  read : ∀ D : ℕ, 7 * 3^z * D < K → ∀ y : ι → ℕ,
    I.Fits (fun j => (y j : ℝ)) ((K+D : ℕ) : ℝ) → Observations v L z ℓ K D

/-- A packing yields a truth assignment with a quantitative guarantee.
This implication also applies to formulas outside the gap promise. -/
theorem Storage.decode (t : Storage I h v W L z ℓ K) (s : Source F b v W)
    (hm : 2 ≤ m) (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m)
    (hz : z = max 1 (Nat.clog 3 L)) (hK : K = (2*m-1) * (840*L))
    {H : ℝ} (hf : I.Feasible H) :
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (9 * (⌊H⌋₊ - K)) := by
  obtain ⟨B,hB,hle,_⟩ :=
    matchingRecovery t.integral t.peak hm s.size ht hL hz hK t.read hf
  obtain ⟨a,ha⟩ := s.recover B hB
  exact ⟨a,ha.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem Storage.gap (t : Storage I h v W L z ℓ K) (s : Source F b v W)
    (hm : 2 ≤ m) (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m)
    (hz : z = max 1 (Nat.clog 3 L)) (hK : K = (2*m-1) * (840*L))
    (hsize : m ≤ 63*M) (hβ : 0 < β) (bad : ∀ a, β*M ≤ (F.violated a).card)
    (H : ℝ) (hf : I.Feasible H) :
    (1 + (fraction β 63 b / 15120) / (Real.log K / Real.log 2)) * K ≤ H := by
  obtain ⟨B,hB,_,hg⟩ := matchingRecovery t.integral t.peak hm s.size ht hL hz hK t.read hf
  exact hg _ (fraction_pos hβ (by decide : 0 < 63) b).le
    (s.deficit (by decide) hsize hβ bad B hB)

/-- The gap decision uses the size of the original formula before the
gap reduction. The threshold is evaluated at the actual peak. -/
theorem Storage.decision {yes : Prop} {C : ℕ}
    (t : Storage I h v W L z ℓ K) (s : Source F b v W)
    (hm : 2 ≤ m) (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m)
    (hz : z = max 1 (Nat.clog 3 L)) (hK : K = (2*m-1) * (840*L))
    (hsize : m ≤ 63*M) (hβ : 0 < β) (hS : 2 ≤ S) (hM : M ≤ S^A)
    (hc : 23+A+A < C) (hgap : ((23+A+A : ℕ) : ℝ) < C * (fraction β 63 b / 15120))
    (hy : yes → ∃ a, F.Satisfies a) (hn : ¬yes → ∀ a, β*M ≤ (F.violated a).card) :
    let d := C * Nat.clog 2 S
    0 < d ∧ K ≤ 2 ^ d ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S ∧
    1 / (d : ℝ) < (fraction β 63 b / 15120) / (Real.log K / Real.log 2) ∧
    ∀ y H, I.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * I.peak ↔ yes) := by
  refine transfer hS (peak_bounds hm hL hK).2.1 (polynomial_peak hS hM hsize hm hL hK)
    hc hgap t.peak ?_ (fun hno => t.gap s hm ht hL hz hK hsize hβ (hn hno))
  intro hyes
  obtain ⟨a,ha⟩ := hy hyes
  obtain ⟨plan⟩ := s.one ha
  exact t.place plan

end DSA.Hardness.Triples
