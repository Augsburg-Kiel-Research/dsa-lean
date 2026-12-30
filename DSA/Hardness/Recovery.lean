/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Address
public import DSA.Hardness.Spacing
public import DSA.Integer
public import DSA.Bounds

@[expose] public section

namespace DSA.Hardness

open Finset

/-- Data from the list trimming and room tests. The prefix provides
local bounds on the counts before and after each ternary division.
The suffix supplies the loads, rank readings and bit comparisons.
The existence of these data for a constructed DSA input is a separate
geometric obligation. -/
def Observations {m q : ℕ} (v : Fin 3 → Fin m → Fin q) (L z ℓ K D : ℕ) : Prop :=
  ∃ (u e : ℕ → ℕ) (R : ℕ) (s : Spacing.Scan K D 1)
    (a : Decode.Slots m R D (210*L) (56*L+8) (Fin (m-R)))
    (w : Fin 3 → Fin m → Fin q),
    u z + 3 * e z = 0 ∧
    (∀ i, z ≤ i → i < ℓ → ∃ red blue : Spacing.Scan K D 5,
      let a := 120 * L * 3 ^ (ℓ - i - 1)
      let fr := (red.failed a).card
      let fb := (blue.failed a).card
      u (i+1) ≤ 3 * (u i + 2 * e i + 3 * fr + fb) ∧
      e (i+1) ≤ e i + 2 * fr + 2 * fb) ∧
    (∀ p ∈ s.tested, (Ico (s.lo p) (s.hi p) ∩ s.busy 0).card = 840*L) ∧
    m ≤ s.tested.card + u ℓ + e ℓ ∧
    R = m - (s.tested.filter (fun p => s.hi p - s.lo p = 840*L)).card ∧
    (∀ g p, p.val < q → (w g p).val = p.val) ∧
    Nonempty (Address.Trace (↥a.regular) (210*L) L v w)

/-- Quantitative recovery, conditional on the prefix and test observations
for small excess. Every real packing yields a matching. A lower bound on
the deficit of every matching implies the logarithmic height gap. -/
theorem matchingRecovery {ι : Type} [Fintype ι] {X : Instance ι} {h : ι → ℕ}
    {m q K L z ℓ : ℕ} {v : Fin 3 → Fin m → Fin q}
    (hi : X.Integral h) (hk : X.peak = K) (hm : 2 ≤ m) (hq : q ≤ m)
    (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L))
    (hK : K = (2*m-1) * (840*L))
    (obs : ∀ D : ℕ, 7 * 3^z * D < K → ∀ y : ι → ℕ,
      X.Fits (fun j => (y j : ℝ)) ((K+D : ℕ) : ℝ) → Observations v L z ℓ K D)
    {H : ℝ} (hf : X.Feasible H) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + 9 * (⌊H⌋₊ - K) ∧
      ∀ γ : ℝ, 0 ≤ γ → γ * m ≤ ((q - M.card : ℕ) : ℝ) →
        (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ H := by
  classical
  obtain ⟨y, hy⟩ := hf
  have hp := hy.peak_le
  rw [hk, Rat.cast_natCast] at hp
  have hfloor : K ≤ ⌊H⌋₊ := Nat.le_floor hp
  let D := ⌊H⌋₊ - K
  have he : K + D = ⌊H⌋₊ := Nat.add_sub_of_le hfloor
  have hpacking : X.Fits (fun j => (⌊y j⌋₊ : ℝ)) ((K+D : ℕ) : ℝ) := by
    rw [he]
    exact hi.fits (ids := Finset.univ.toList) (by simp) (hi.floor hy _)
  obtain ⟨hzℓ, hℓL, hr⟩ := level_bounds hm ht hL hz
  obtain ⟨pos, _, bound, _, _⟩ := peak_bounds hm hL hK
  have recover : ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + 9*D := by
    by_cases small : 7 * 3^z * D < K
    · obtain ⟨u,e,R,s,a,w,h0,step,hB,hc,hR,hw,⟨trace⟩⟩ := obs D small _ hpacking
      have hR' := Spacing.scanned_prefix hzℓ hℓL pos h0 step s hB hc hR
      have hwid : m ≤ 2^L := hL.symm ▸ Nat.le_pow_clog (by decide : 1 < 2) m
      exact Address.decode a trace pos (by omega) rfl hR' hq hwid hw
    · have hbig := matching_loss (ν := 0) (D := D) pos hr bound hq (fun hh => (small hh).elim)
      exact ⟨∅, by simp, by omega⟩
  obtain ⟨M, hinj, hsize⟩ := recover
  refine ⟨M, hinj, hsize, fun γ hγ hgap => ?_⟩
  have hg := logarithmic_gap (D := D) hγ hm hL hK hr hq hgap (by omega)
  rw [he] at hg
  exact hg.trans (Nat.floor_le hy.nonneg)

end DSA.Hardness
