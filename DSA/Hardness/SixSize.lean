/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Six
public import DSA.Hardness.HeightsReduction

@[expose] public section

/-!
# Exact dimensions of the grid with six fixed heights
-/

namespace DSA.Hardness.Grid
open Finset

variable {m q u : ℕ} (hu : 0 < u) (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m)

theorem six_test_heights : (sixTests v W L hm).tape.heights = {5,6,7} := by
  ext x
  simp only [Prefix.mem_heights, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    have h : 5 ≤ (sixTests v W L hm).tape.height i ∧ (sixTests v W L hm).tape.height i ≤ 7 :=
      Tests.compile_bounds _ _ _ _ _ i
    omega
  · let r : Fin m := ⟨0,hm⟩
    have h : (sixTests v W L hm).Prepared 6 := Tests.compile_prepared _ _ _ _ _
    have ht := h.initial_height (n := 0) (by decide)
    rintro (rfl | rfl | rfl)
    · exact ⟨_,ht 1 r⟩
    · exact ⟨_,ht 2 r⟩
    · exact ⟨_,ht 0 r⟩

theorem plain_heights {R : Type} [Fintype R] (r : R) {w : ℕ} (hw : 0 < w) :
    (plain R hw).P.heights = {w} := by
  ext n
  rw [Prefix.mem_heights,mem_singleton]
  constructor
  · rintro ⟨_,rfl⟩
    rfl
  · rintro rfl
    exact ⟨r,rfl⟩

theorem six_heights : (six hu v W L hm).heights = {5,6,7,12,24,48} := by
  rw [six,heights,Prefix.splice_heights,plain_heights (corner hu),six_test_heights]
  ext n
  simp only [mem_insert,mem_union,mem_singleton]
  omega

include hu in
theorem six_jobs (he : m = 2*u^2) :
    Fintype.card (Job u (Block u ⊕ (sixTests v W L hm).Job)) = (56*L+25)*m+1 := by
  rw [job_card hu,Fintype.card_sum,block_card,← he,sixTests,Tests.program_jobs]
  ring

theorem six_slots : (six hu v W L hm).T+1 = 56*L*m+4*u+18 := by
  rw [six,slots]
  change 0+1+(sixTests v W L hm).tape.T+1+4*u+1 = _
  rw [Nat.zero_add, Nat.add_assoc 1 _ 1,sixTests,Tests.program_slots]
  omega

end DSA.Hardness.Grid
