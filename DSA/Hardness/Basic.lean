/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Canonical
public import DSA.Hardness.Reduction
public import DSA.Hardness.TestSeat

@[expose] public section

/-!
# The two directions of the basic reduction

The output is computed from the formula alone. Each input clause has
three literal positions. Repetition and unused variables are allowed.
The gap promise is only used in the No direction.
-/

namespace DSA.Hardness

open Finset Triples Tests

namespace Prefix.Scale

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) {v W : Fin 3 → Fin m → Fin q}

theorem layout (plan : Plan v W 1) :
    Nonempty ((p.tests v W).tape.Layout m (4*(210*L))) :=
  program_layout plan L p.rows_pos p.large

theorem integral_yes (plan : Plan v W 1) :
    ∃ y, (p.reduction v W).Packed y K := by
  obtain ⟨lay⟩ := p.layout plan
  rw [show 4*(210*L) = 7*(120*L) by omega] at lay
  obtain ⟨y,h⟩ := embed (show 0 < 120*L by have := p.pos;omega) p.width lay
  rw [← p.cap] at h
  exact ⟨y,h⟩

end Prefix.Scale

namespace Triples.Basic

variable {M V b : ℕ} (F : Formula M V) (hM : 0 < M)

def output :=
  (scale hM).reduction (values (extra M) F) (witnesses (extra M) F)

theorem exact_peak : (output F hM).input.peak = (peak M : ℚ) :=
  (scale hM).actual_peak (canonical_lists _ F)

theorem counts :
    Fintype.card ((scale hM).front.J ⊕
      ((scale hM).tests (values (extra M) F) (witnesses (extra M) F)).Job) =
      (56*bits M+25)*rows M+3^start M-7 ∧
    (output F hM).T + 1 =
      56*bits M*rows M+17+5*((3^start M-1)/2)+8*(depth M-start M) :=
  (scale hM).dimensions _ _

variable {F}

theorem yes {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (output F hM).Packed y (peak M) := by
  obtain ⟨A,hA,hq⟩ := padded_perfect (extra M) F ha
  obtain ⟨plan⟩ := plan_of_matching _ (by omega) (canonical_lists _ F) A hA hq
  exact (scale hM).integral_yes plan

theorem feasible_iff :
    (output F hM).input.Feasible (peak M) ↔ ∃ a, F.Satisfies a := by
  constructor
  · intro hf
    obtain ⟨B,hB,hord,_⟩ := (scale hM).decode (by unfold rows;omega)
      (canonical_lists (extra M) F) hf
    rw [Nat.floor_natCast, Nat.sub_self, mul_zero, add_zero] at hord
    have bounded : F.Bounded (3*M) := by
      intro i
      exact (card_filter_le _ _).trans (by simp [Occ,Nat.mul_comm])
    obtain ⟨a,ha⟩ := padded_sound (extra M) F bounded B hB
    change (F.violated a).card ≤ max 1 (3*M/2) * (6*M+extra M-B.card) at ha
    rw [Nat.sub_eq_zero_of_le hord, Nat.mul_zero] at ha
    refine ⟨a,?_⟩
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    intro c
    by_contra hn
    have hc : c ∈ F.violated a := mem_filter.mpr ⟨mem_univ _,fun j hj => hn ⟨j,hj⟩⟩
    simp [he] at hc
  · rintro ⟨a,ha⟩
    obtain ⟨y,h⟩ := yes hM ha
    exact ⟨_,h⟩

theorem sound (hb : F.Bounded b) {H : ℝ} (hf : (output F hM).input.Feasible H) :
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (9 * (⌊H⌋₊ - peak M)) :=
  (scale hM).recover_assignment (canonical_source _ _ hb) hf

theorem gap {β : ℝ} (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) (H : ℝ)
    (hf : (output F hM).input.Feasible H) :
    (1 + (fraction β 63 b / 15120) / (Real.log (peak M) / Real.log 2)) * peak M ≤ H :=
  (scale hM).no_case (canonical_source _ _ hb) (row_bounds hM).2 hβ bad H hf

end Triples.Basic
end DSA.Hardness
