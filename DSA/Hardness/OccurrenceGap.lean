/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceRepair
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
## Exact gap transfer to bounded occurrence

The copying construction multiplies the number of clauses by the
constant one plus three times the degree. Majority decoding never
increases the absolute number of violated clauses.
-/

namespace DSA.Hardness.Triples.Occurrence
open Finset
variable {M V D : ℕ} {F : Formula M V} {β : ℝ}

theorem count (M D : ℕ) : M+M*3*D = M*(1+3*D) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]

theorem positive (D : ℕ) (hβ : 0 < β) : 0 < β / (1 + 3*(D : ℝ)) :=
  div_pos hβ (add_pos_of_pos_of_nonneg zero_lt_one
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_nonneg (α := ℝ) (3*D))))

namespace Graph
variable (G : Graph F D)

theorem bad (h : ∀ a, β*M ≤ (F.violated a).card) (b : Fin (M*3) → Bool) :
    β / (1 + 3*(D : ℝ)) * ((M+M*3*D : ℕ) : ℝ) ≤ (G.copy.violated b).card := by
  have pos : (0 : ℝ) < 1 + 3*(D : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_nonneg (α := ℝ) (3*D)))
  refine le_trans (le_of_eq ?_) ((h _).trans (Nat.cast_le.mpr (G.decode_bound b)))
  rw [count M D, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    mul_comm (M : ℝ), ← mul_assoc, div_mul_cancel₀ _ pos.ne']

theorem sat_iff : (∃ b, G.copy.Satisfies b) ↔ ∃ a, F.Satisfies a := by
  constructor
  · rintro ⟨b,hb⟩
    have empty : G.copy.violated b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨j,hj⟩ := hb c
      exact (mem_filter.mp hc).2 j hj
    have h := G.decode_bound b
    rw [empty,card_empty,Nat.le_zero,card_eq_zero] at h
    refine ⟨decode F b, fun c => ?_⟩
    by_contra miss
    have bad : c ∈ F.violated (decode F b) :=
      mem_filter.mpr ⟨mem_univ _, fun j hj => miss ⟨j,hj⟩⟩
    rw [h] at bad
    exact notMem_empty _ bad
  · rintro ⟨a,ha⟩
    exact ⟨_,G.yes ha⟩

end Graph
end DSA.Hardness.Triples.Occurrence
