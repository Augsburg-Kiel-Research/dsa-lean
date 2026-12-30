/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RoundsGap
public import DSA.Hardness.Transfer

@[expose] public section

/-!
# Comparing the number of copies using integer arithmetic

The absolute approximation guarantee for either problem implies that
the returned count is feasible for Round-UFP and approximates every
Round-SAP solution. These two implications suffice for one common test.
-/

namespace DSA.Hardness.Triples.Rounds

variable {M V S C b : ℕ} {F : Formula M V} (hM : 0 < M)

theorem bits_bound (hsize : 21*M ≤ S^2) : bits M ≤ 2 * Nat.clog 2 S := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm 2 (Nat.clog 2 S), pow_mul]
  exact hsize.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) S) 2)

theorem accuracy {γ : ℝ} (hS : 2 ≤ S) (hsize : 21*M ≤ S^2)
    (hc : 500 < C * γ) (hm : 0 < bits M) :
    let d := C * Nat.clog 2 S
    0 < d ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S ∧
    1 / (d : ℝ) < γ / (250 * bits M) := by
  have hp : 0 < C := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hc
    norm_num at hc
  obtain ⟨hd, _, lo, hi⟩ := exponent_bounds hS hp
  refine ⟨hd,lo,hi,?_⟩
  apply (div_lt_div_iff₀ (Nat.cast_pos.mpr hd) (by positivity)).mpr
  rw [one_mul, Nat.cast_mul, ← mul_assoc γ, mul_comm γ]
  have lt := mul_lt_mul_of_pos_right hc
    (Nat.cast_pos.mpr (Nat.clog_pos (by decide : 1 < 2) hS) : (0 : ℝ) < Nat.clog 2 S)
  refine lt_of_le_of_lt ?_ lt
  exact_mod_cast (show 250 * bits M ≤ 500 * Nat.clog 2 S by have := bits_bound hsize; omega)

/-- The same threshold works when the output is a Round-UFP assignment
and its size guarantee refers to the more restrictive Round-SAP optimum. -/
theorem decision {Y : Prop} {β : ℝ} (hb : F.Bounded b) (hβ : 0 < β)
    (hS : 2 ≤ S) (hsize : 21*M ≤ S^2) (hc : 500 < C * fraction β 21 b)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card) :
    let d := C * Nat.clog 2 S
    0 < d ∧ S ≤ 2 ^ (d / C) ∧ 2 ^ (d / C) < 2 * S ∧
    ∀ N, (output F hM).RoundUFP N 24 →
      (∀ n, (output F hM).RoundSAP n 24 → (N : ℝ) ≤ (1 + 1 / (d : ℝ)) * n) →
      (N*d ≤ (d+1)*(21*M) ↔ Y) := by
  obtain ⟨hd, hlo, hhi, sep⟩ := accuracy hS hsize hc (by have := bits_lower hM; omega)
  let d := C * Nat.clog 2 S
  refine ⟨hd,hlo,hhi,?_⟩
  intro N hf approx
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have test : N*d ≤ (d+1)*(21*M) ↔ (N : ℝ) ≤ (1 + 1 / (d : ℝ)) * (21*M : ℕ) := by
    have eq : 1 + 1 / (d : ℝ) = (d + 1 : ℝ) / d := by rw [add_div, div_self hd'.ne']
    rw [eq, div_mul_eq_mul_div, le_div_iff₀ hd']
    norm_cast
  refine test.trans ⟨?_, ?_⟩
  · intro ht
    by_contra hno
    have lower := gap hM hb hβ (hn hno) hf
    have strict := mul_lt_mul_of_pos_right (add_lt_add_right sep 1)
      (Nat.cast_pos.mpr (by omega : 0 < 21*M) : (0 : ℝ) < (21*M : ℕ))
    exact (not_lt_of_ge lower) (ht.trans_lt strict)
  · intro h
    obtain ⟨a,ha⟩ := hy h
    exact approx _ (yes hM ha)

end DSA.Hardness.Triples.Rounds
