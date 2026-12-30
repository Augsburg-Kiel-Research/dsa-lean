/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Combined

@[expose] public section

/-!
# Recovery using a timed test in the actual gaps

For soundness the suffix needs only its checkpoint totals and the
separate-room implication. Its peak and completeness are needed only
for the two-sided decision statement.
-/

namespace DSA.Hardness.Prefix.Scale
open Finset Triples

variable {m ℓ L z K k q : ℕ} (p : Scale m ℓ L z K)
    {I : Type} [Fintype I] {S : Prefix I} {v W : Fin 3 → Fin m → Fin q}
    (c : S.Checks m (210*L) k) (hk : k ≤ 64*L) (read : c.Reads v)

include hk read

theorem recovery (hq : q ≤ m) {H : ℝ} (hf : (p.combined S).input.Feasible H) :
    ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧
      q ≤ B.card + 9 * (⌊H⌋₊ - K) ∧
      ∀ γ : ℝ, 0 ≤ γ → γ * m ≤ ((q - B.card : ℕ) : ℝ) →
        (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ H := by
  classical
  obtain ⟨y,hy⟩ := hf
  have hp := hy.peak_le
  rw [combined,splice_peak_eq,p.spec.peak,← p.cap] at hp
  have hfloor : K ≤ ⌊H⌋₊ := by
    apply Nat.le_floor
    have le : (K : ℚ) ≤ max (K : ℚ) (p.front.P.blueLoad + S.input.peak) := le_max_left _ _
    exact (by exact_mod_cast le :
      (K : ℝ) ≤ ((max (K : ℚ) (p.front.P.blueLoad + S.input.peak) : ℚ) : ℝ)).trans hp
  let D := ⌊H⌋₊ - K
  have he : K + D = ⌊H⌋₊ := Nat.add_sub_of_le hfloor
  have hf' : (p.combined S).Packed (fun j => ⌊y j⌋₊) (K+D) := by
    rw [he]
    have hi := (p.combined S).integral
    exact hi.fits (ids := Finset.univ.toList) (by simp) (hi.floor hy _)
  have get : ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧ q ≤ B.card + 9*D := by
    by_cases small : 7 * 3^z * D < K
    · exact p.small_matching c hk read small hf'
    · have hbig := matching_loss (ν := 0) (D := D) p.pos p.levels.2.2
        (peak_bounds p.size p.bits p.peak).2.2.1 hq (fun hh => (small hh).elim)
      exact ⟨∅, by simp, by omega⟩
  obtain ⟨B,hB,hs⟩ := get
  refine ⟨B,hB,hs,fun γ hg hb => ?_⟩
  have hh := logarithmic_gap (D := D) hg p.size p.bits p.peak p.levels.2.2 hq hb (by omega)
  rw [he] at hh
  exact hh.trans (Nat.floor_le hy.nonneg)

variable {M V b : ℕ} {F : Formula M V} (s : Source F b v W)

include s

theorem assignment {H : ℝ} (hf : (p.combined S).input.Feasible H) :
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (9 * (⌊H⌋₊ - K)) := by
  obtain ⟨B,hB,hs,_⟩ := p.recovery c hk read s.size hf
  obtain ⟨a,ha⟩ := s.recover B hB
  exact ⟨a,ha.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem gap {β : ℝ} (hm : m ≤ 63*M) (hβ : 0 < β) (bad : ∀ a, β*M ≤ (F.violated a).card)
    (H : ℝ) (hf : (p.combined S).input.Feasible H) :
    (1 + (fraction β 63 b / 15120) / (Real.log K / Real.log 2)) * K ≤ H := by
  obtain ⟨B,hB,_,hg⟩ := p.recovery c hk read s.size hf
  exact hg _ (fraction_pos hβ (by decide : 0 < 63) b).le
    (s.deficit (by decide) hm hβ bad B hB)

theorem decision {yes : Prop} {N A C : ℕ} {β : ℝ}
    (hs : S.input.peak = ((m*(4*(210*L)) : ℕ) : ℚ))
    (pack : Plan v W 1 → Nonempty (S.Layout m (4*(210*L))))
    (hm : m ≤ 63*M) (hβ : 0 < β) (hn : 2 ≤ N) (hM : M ≤ N^A)
    (hc : 23+A+A < C) (hgap : ((23+A+A : ℕ) : ℝ) < C * (fraction β 63 b / 15120))
    (hy : yes → ∃ a, F.Satisfies a) (hno : ¬yes → ∀ a, β*M ≤ (F.violated a).card) :
    let d := C * Nat.clog 2 N
    let X := (p.combined S).input
    0 < d ∧ K ≤ 2 ^ d ∧ N ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * N ∧
    1 / (d : ℝ) < (fraction β 63 b / 15120) / (Real.log K / Real.log 2) ∧
    ∀ y H, X.Approx (1 + 1 / (d : ℝ)) y H →
      (H ≤ (1 + 1 / (d : ℝ)) * X.peak ↔ yes) := by
  refine transfer hn (peak_bounds p.size p.bits p.peak).2.1
    (polynomial_peak hn hM hm p.size p.bits p.peak) hc hgap (p.full_peak S hs) ?_
    (fun no => p.gap c hk read s hm hβ (hno no))
  intro hyes
  obtain ⟨a,ha⟩ := hy hyes
  obtain ⟨plan⟩ := s.one ha
  obtain ⟨layout⟩ := pack plan
  exact p.place S layout

end DSA.Hardness.Prefix.Scale
