/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Basic
public import DSA.Hardness.TestFloor
public import DSA.Hardness.FillerPlace

@[expose] public section

/-!
# Optional constant load in the logarithmic gap reduction

At most m extra unit jobs are needed at any slot. All of them
start after the final prefix checkpoint. The construction depends
only on the load, and preserves every feasible height.
-/

namespace DSA.Hardness
open Tests

namespace Prefix.Scale

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) {v W : Fin 3 → Fin m → Fin q}

theorem filler_count (hw : Lists v W) :
    Fintype.card ((p.reduction v W).Extra K) ≤ m*(56*L*m+16) := by
  let S := (p.tests v W).tape
  have he : (p.reduction v W).T + 1 - (p.front.P.T + 1) = 56*L*m+16 := by
    change p.front.P.T+1+S.T+1-(p.front.P.T+1) = _
    have hs : S.T+1 = 56*L*m+16 := program_slots v W L _ _ _
    omega
  rw [Nat.mul_comm m, ← he]
  apply (p.reduction v W).extra_card_le K
  · intro t ht _
    rw [reduction,combined,splice_left_load _ _ (by omega),p.spec.full t (by omega),← p.cap]
  · intro t ht he'
    change t ≤ p.front.P.T+1+S.T at he'
    obtain ⟨i,hi,rfl⟩ : ∃ i, i ≤ S.T ∧ t = p.front.P.T+1+i :=
      ⟨t-(p.front.P.T+1),by omega,by omega⟩
    have low : ((m*(4*(210*L)) : ℕ) : ℚ) ≤ S.input.load i + m :=
      program_floor hw L p.rows_pos p.large i hi
    have mass : (p.front.P.blueLoad + m*(4*(210*L))) = K := by
      rw [p.blue_load,← Nat.add_mul,show m-1 + m = 2*m-1 by have := p.size;omega,p.peak]
      ring
    change (K : ℚ) ≤ (p.front.P.splice S).input.load (p.front.P.T+1+i : ℕ) + m
    rw [splice_right_load _ _ hi, add_assoc]
    exact (by rw [← Nat.cast_add, mass] :
      (K : ℚ) = p.front.P.blueLoad + ((m*(4*(210*L)) : ℕ) : ℚ)).le.trans
        (add_le_add_right low _)

end Prefix.Scale

namespace Triples.Basic

variable {M V : ℕ} (F : Formula M V) (hM : 0 < M)

def filled := (output F hM).fill (peak M)

theorem constant_load :
    (filled F hM).input.peak = peak M ∧
    (∀ t : ℚ, 0 ≤ t → t < (((output F hM).T+1 : ℕ) : ℚ) →
      (filled F hM).input.load t = peak M) ∧
    (∀ H : ℝ, (filled F hM).input.Feasible H ↔ (output F hM).input.Feasible H) ∧
    Fintype.card ((output F hM).Extra (peak M)) ≤ rows M * (56*bits M*rows M+16) :=
  ⟨(output F hM).fill_peak _ (exact_peak F hM),
    fun _ => (output F hM).fill_load_rat _ (exact_peak F hM),
    (output F hM).fill_feasible_iff _ (exact_peak F hM),
    (scale hM).filler_count (canonical_lists _ F)⟩

end Triples.Basic
end DSA.Hardness
