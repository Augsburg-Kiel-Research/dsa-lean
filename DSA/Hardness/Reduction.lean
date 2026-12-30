/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.CombinedGap
public import DSA.Hardness.TestRead
public import DSA.Hardness.TestPeak

@[expose] public section

/-!
# The explicit logarithmic gap instance

The timed instance takes its parameters from the number of triples.
Both the separating prefix and the complete program of rank and class
tests are fixed before a packing is considered.
-/

namespace DSA.Hardness.Prefix.Scale
open Tests Triples Finset

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) (v W : Fin 3 → Fin m → Fin q)

include p in
theorem rows_pos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) p.size

include p in
theorem large : 6 ≤ 210*L := by have := p.pos; omega

def tests : Calendar m := compile (program v W L) q (210*L) p.rows_pos p.large

def reduction := p.combined (p.tests v W).tape

theorem prepared : (p.tests v W).Prepared (210*L) :=
  compile_prepared _ _ _ _ _

theorem late : (p.tests v W).last-3 ≤ 64*L := by
  have := p.pos
  rw [tests,program_later]
  omega

variable {v W}

theorem reads (hq : q ≤ m) (hw : Lists v W) :
    (p.prepared v W).checks.Reads v :=
  program_reads hq (by rw [p.bits]; exact Nat.le_pow_clog (by decide) m) hw _ _

theorem test_peak (hw : Lists v W) :
    (p.tests v W).tape.input.peak = ((m*(4*(210*L)) : ℕ) : ℚ) :=
  program_peak hw L p.rows_pos p.large

theorem actual_peak (hw : Lists v W) :
    (p.reduction v W).input.peak = (K : ℚ) :=
  p.full_peak _ (p.test_peak hw)

theorem dimensions (v W : Fin 3 → Fin m → Fin q) :
    Fintype.card (p.front.J ⊕ (p.tests v W).Job) = (56*L+25)*m+3^z-7 ∧
    (p.reduction v W).T + 1 = 56*L*m+17+5*((3^z-1)/2)+8*(ℓ-z) := by
  have head := p.spec.jobs
  rw [← p.width,p.heads] at head
  have := p.heads
  have := p.size
  constructor
  · rw [Fintype.card_sum, tests, program_jobs, Nat.add_mul, Nat.add_mul]
    omega
  · change p.front.P.T + 1 + (p.tests v W).tape.T + 1 = _
    rw [Nat.add_assoc (p.front.P.T + 1),p.spec.time,tests,program_slots]
    omega

theorem decode {H : ℝ} (hq : q ≤ m) (hw : Lists v W)
    (hf : (p.reduction v W).input.Feasible H) :
    ∃ B : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑B) ∧
      q ≤ B.card + 9 * (⌊H⌋₊ - K) ∧
      ∀ γ : ℝ, 0 ≤ γ → γ * m ≤ ((q - B.card : ℕ) : ℝ) →
        (1 + (γ / 15120) / (Real.log K / Real.log 2)) * K ≤ H :=
  p.recovery _ (p.late _ _) (p.reads hq hw) hq hf

variable {M V b : ℕ} {F : Formula M V} (s : Source F b v W)
include s

theorem recover_assignment {H : ℝ} (hf : (p.reduction v W).input.Feasible H) :
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (9 * (⌊H⌋₊ - K)) :=
  p.assignment _ (p.late _ _) (p.reads s.size s.lists) s hf

theorem no_case {β : ℝ} (hm : m ≤ 63*M) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (H : ℝ) (hf : (p.reduction v W).input.Feasible H) :
    (1 + (fraction β 63 b / 15120) / (Real.log K / Real.log 2)) * K ≤ H :=
  p.gap _ (p.late _ _) (p.reads s.size s.lists) s hm hβ bad H hf

end DSA.Hardness.Prefix.Scale
