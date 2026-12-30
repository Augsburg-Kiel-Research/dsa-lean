/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionRound

/-!
# Bit length of the peak and number of height classes

Both estimates use the original accuracy parameter d, even though
the integer reduction chooses its grid at accuracy ε/8.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D d K : ℕ} {ε : ℚ}

theorem accuracy_eighth (ε : ℚ) : Rounding.accuracy (ε/8) ≤ 8 * Rounding.accuracy ε := by
  rw [Rounding.accuracy,Nat.ceil_le,Nat.cast_mul,Nat.cast_ofNat]
  have he : 1 / (ε/8) = 8 * (1/ε) := by rw [div_div_eq_mul_div]; ring
  exact he.le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))

theorem degree_bound (ε : ℚ) : Sweep.D (ε/8) ≤ 8192 * Rounding.accuracy ε := by
  change 1024 * Rounding.accuracy (ε/8) ≤ _
  exact (Nat.mul_le_mul_left 1024 (accuracy_eighth ε)).trans_eq (Nat.mul_assoc _ _ _).symm

theorem digits_bound (he : D ≤ 8192*d) :
    bits D ≤ 18350080000*d*(d.log2+1) := by
  have hh : D.log2 < 13 + (d.log2+1) := by
    by_cases hz : D = 0
    · simp [hz]
    rw [Nat.log2_lt hz,pow_add]
    exact he.trans_lt (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide : 0 < 8192))
  calc
    bits D ≤ 160000*(8192*d)*(14*(d.log2+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (by omega)
    _ = _ := by ring

/-- The factor 2 includes one spare bit at the front of the integer peak. -/
theorem peak_bits (hε : 0 < ε) (hk : K ≤ integerBound (Sweep.D (ε/8))) :
    let d := Rounding.accuracy ε
    (2*K).log2 ≤ 18350088194*d*(d.log2+1) := by
  let D := Sweep.D (ε/8)
  let d := Rounding.accuracy ε
  have hd : 0 < d := Rounding.accuracy_pos hε
  have he : D ≤ 8192*d := degree_bound _
  have hb : bits D ≤ 18350080000*d*(d.log2+1) := digits_bound he
  have ht : 2*K < 2^(D + 2 + bits D) := by
    calc
      _ ≤ 4 * D * tinyDen D (base D) := (Nat.mul_le_mul_left 2 hk).trans_eq
        (by change 2 * (2 * D * _) = _; ring)
      _ < 4 * 2^D * 2^bits D := by
        have h := precision_large hε
        have hn := precision_pos D (lt_of_lt_of_le (by omega) (base_large h))
        exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide))
          (tiny_le h) (by unfold tinyDen; positivity)
      _ = _ := by rw [pow_add,pow_add,mul_comm (2^D)]; rfl
  change _ ≤ 18350088194*d*(d.log2+1)
  by_cases hz : 2*K = 0
  · simp [hz]
  have hx := (Nat.log2_lt hz).mpr ht
  have hl : d ≤ d * (d.log2+1) := Nat.le_mul_of_pos_right d (Nat.succ_pos d.log2)
  rw [mul_assoc] at hb ⊢
  omega

theorem class_count (hε : 0 < ε) :
    let d := Rounding.accuracy ε
    classes (Sweep.D (ε/8)) + 1 ≤ 150323855360001*d^2*(d.log2+1) := by
  let d := Rounding.accuracy ε
  have hd : 0 < d := Rounding.accuracy_pos hε
  have he := degree_bound ε
  have hp : 1 ≤ d^2 * (d.log2+1) := Nat.mul_pos (Nat.pow_pos hd) (Nat.succ_pos _)
  exact (Nat.add_le_add (Nat.mul_le_mul he (digits_bound he)) hp).trans_eq (by
    change 8192*d*(18350080000*d*(d.log2+1)) + d^2*(d.log2+1) = 150323855360001*d^2*(d.log2+1)
    ring)

theorem integer_peak {f : ι → ℕ} (hi : X.Integral f) : X.peak = ↑⌈X.peak⌉₊ := by
  have h : X.peak ∈ insert 0 (univ.image (fun i => X.load (X.start i))) := max'_mem _ _
  rcases mem_insert.mp h with h | h
  · simp [h]
  obtain ⟨i,_,he⟩ := mem_image.mp h
  rw [← he,Instance.load]
  simp only [hi _,← Nat.cast_sum,Nat.ceil_natCast]

/-- Concrete bounds for the integer output, including exact integrality
of the rational peak. -/
theorem rounded_size (hε : 0 < ε) (hl : ∀ i, tiny (Sweep.D (ε/8)) ≤ X.height i)
    (hp : X.peak ≤ 1 + 6 * tau (Sweep.D (ε/8))) :
    let d := Rounding.accuracy ε
    let G := grid (Sweep.D (ε/8)) (precision_large hε)
    let Y := G.rounded X
    Y.Integral (fun i => G.round (X.height i)) ∧ Y.peak = ↑⌈Y.peak⌉₊ ∧
    (2*⌈Y.peak⌉₊).log2 ≤ 18350088194*d*(d.log2+1) ∧
    (univ.image Y.height).card ≤ 150323855360001*d^2*(d.log2+1) := by
  let G := grid (Sweep.D (ε/8)) (precision_large hε)
  exact ⟨G.integral X,integer_peak (G.integral X),
    peak_bits hε (peak_bound (precision_large hε) hl hp),
    (class_bound (precision_large hε) X).trans (class_count hε)⟩

end DSA.Reduction
