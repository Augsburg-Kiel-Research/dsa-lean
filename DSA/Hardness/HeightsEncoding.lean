/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeightsReduction

@[expose] public section

/-!
# Size and encoding bounds for the unfilled instance

The number of requests bounds the number of slots. It also bounds
the magnitude of every integer in the request list up to a factor
of thirty. In particular a fixed number of bits per integer suffices
once the bit length of the row count is known.
-/

namespace DSA.Hardness.Prefix.Scale

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) (v W : Fin 3 → Fin m → Fin q)

include p in
theorem bits_lt : L < m := by
  have hm := p.size
  have h : m-1 < 2^(m-1) := Nat.lt_two_pow_self
  rw [p.bits]
  exact lt_of_le_of_lt (Nat.clog_le_of_le_pow (show m ≤ 2^(m-1) by omega)) (by omega)

theorem size_bounds :
    56*L*m ≤ (p.reduction v W).T + 1 ∧
    (p.reduction v W).T + 1 ≤ Fintype.card (p.front.J ⊕ (p.tests v W).Job) ∧
    Fintype.card (p.front.J ⊕ (p.tests v W).Job) ≤ 84*L*m := by
  obtain ⟨hc,ht⟩ := p.dimensions v W
  simp only [hc,ht,Nat.add_mul,Nat.mul_assoc 56,Nat.mul_assoc 84]
  clear hc ht
  have ht := p.heads
  have := p.size
  have := p.levels.2.2
  have := p.rounds
  have := p.bits_lt
  have := Nat.le_mul_of_pos_left m p.pos
  have := Nat.le_mul_of_pos_right L p.rows_pos
  have h := Nat.sub_add_cancel (show 7 ≤ 56*(L*m)+25*m+3^z by omega)
  omega

theorem peak_size :
    10*Fintype.card (p.front.J ⊕ (p.tests v W).Job) ≤ K ∧
    K ≤ 30*Fintype.card (p.front.J ⊕ (p.tests v W).Job) := by
  obtain ⟨h₁,h₂,h₃⟩ := p.size_bounds v W
  obtain ⟨_,_,hlo,hhi,_⟩ := peak_bounds p.size p.bits p.peak
  rw [Nat.mul_assoc] at hlo hhi h₁ h₃
  rw [Nat.mul_comm m L] at hhi
  omega

include p in
theorem largest_le_peak : 3*K/3^z ≤ K := by
  have hh : 3 ≤ 3^z := by
    have := p.nonzero
    omega
  have h' := Nat.mul_le_mul_right (3*K/3^z) hh
  rw [Nat.mul_comm (3^z), ← p.largest_eq, p.largest_mul] at h'
  rw [← p.largest_eq]
  omega

theorem entry_bounds (i : p.front.J ⊕ (p.tests v W).Job) :
    (p.reduction v W).start i < (p.reduction v W).stop i ∧
    (p.reduction v W).stop i ≤ Fintype.card (p.front.J ⊕ (p.tests v W).Job) ∧
    (p.reduction v W).height i ≤ 30*Fintype.card (p.front.J ⊕ (p.tests v W).Job) := by
  have hm : (p.reduction v W).height i ≤ 3*K/3^z :=
    (p.maximum v W).2 (mem_heights.mpr ⟨i,rfl⟩)
  exact ⟨(p.reduction v W).valid i,
    ((p.reduction v W).endBy i).trans (p.size_bounds v W).2.1,
    hm.trans (p.largest_le_peak.trans (p.peak_size v W).2)⟩

/-- Each endpoint and height fits in 13L+1 binary digits. -/
theorem entry_bits (i : p.front.J ⊕ (p.tests v W).Job) :
    (p.reduction v W).start i < 2^(13*L+1) ∧
    (p.reduction v W).stop i < 2^(13*L+1) ∧
    (p.reduction v W).height i < 2^(13*L+1) := by
  have h : K ≤ 2^(13*L) := (Nat.le_pow_clog (by decide : 1 < 2) K).trans
    (Nat.pow_le_pow_right (by decide) p.clog_bounds.2)
  have hc := (p.peak_size v W).1
  obtain ⟨hs,he,_⟩ := p.entry_bounds v W i
  have hm : (p.reduction v W).height i ≤ 3*K/3^z :=
    (p.maximum v W).2 (mem_heights.mpr ⟨i,rfl⟩)
  have := p.largest_le_peak
  have : 0 < 2^(13*L) := by positivity
  rw [pow_succ]
  omega

end DSA.Hardness.Prefix.Scale
