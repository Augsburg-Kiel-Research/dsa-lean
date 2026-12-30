/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.JoinResults
public import DSA.BatchParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# An exponential range of admissible batch counts

Take the accuracy to be 1/(285600 L). With ξ = 1/571200 the
exponential limit is exactly 2^(L/2). Squaring removes the real
power. An elementary induction from L = 160 controls the cubic
factor in the small-request threshold.
-/

namespace DSA.Hardness.Joining.Width

def accuracy (L : ℕ) : ℚ := 1/(285600*L)

def xi : ℚ := 1/571200

theorem xi_pos : 0 < xi := by unfold xi; norm_num

variable {L M m ℓ z : ℕ}

theorem accuracy_pos (hL : 0 < L) : 0 < accuracy L := by
  unfold accuracy
  positivity

theorem accuracy_le (hL : 0 < L) : accuracy L ≤ 1/100 := by
  have one : 1 ≤ (L : ℚ) := by exact_mod_cast hL
  unfold accuracy
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem queues_le (_hL : 0 < L) : ((26*L : ℕ) : ℚ) ≤ 1/accuracy L := by
  rw [accuracy,one_div_one_div,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

def params (hL : 0 < L) (hM : 0 < M) : Batch.Params where
  a := accuracy L
  Q := 26*L
  M := M
  pos := accuracy_pos hL
  lim := accuracy_le hL
  queues := by omega
  count := hM

/-- The gap in the unsplit instance is exactly twenty accuracy units. -/
theorem twenty (L : ℕ) : 20*(accuracy L : ℝ) = 1/(14280*(L : ℝ)) := by
  unfold accuracy
  push_cast
  by_cases h : L = 0
  · simp [h]
  field_simp
  norm_num

theorem exponent (L : ℕ) : (xi : ℝ)/(accuracy L : ℝ) = (L : ℝ)/2 := by
  unfold xi accuracy
  push_cast
  rw [div_div_eq_mul_div]
  ring

theorem square_limit (limit : (M : ℝ) ≤ 2 ^ ((xi : ℝ)/(accuracy L : ℝ))) :
    M^2 ≤ 2^L := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg M : (0 : ℝ) ≤ M) limit 2
  rw [exponent,pow_two ((2 : ℝ)^((L : ℝ)/2)),← Real.rpow_add (by norm_num),
    add_halves,Real.rpow_natCast] at h
  exact_mod_cast h

private theorem growth (n : ℕ) (hn : 9 ≤ n) : (n+1)^6 ≤ 2*n^6 := by
  have h := Nat.pow_le_pow_left (show 9*(n+1) ≤ 10*n by omega) 6
  rw [mul_pow,mul_pow] at h
  omega

private def factor : ℕ := 64*26*4*285600^2

private theorem cubic (hL : 160 ≤ L) : (factor * L^3)^2 ≤ 2^L := by
  rw [mul_pow,← pow_mul]
  change factor^2 * L^6 ≤ 2^L
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    refine (Nat.mul_le_mul_left _ (growth n (by omega))).trans ?_
    rw [mul_left_comm,pow_succ' 2 n]
    exact Nat.mul_le_mul_left 2 ih

theorem peak_lower (p : Family m ℓ L z) : 2^L ≤ K m := by
  have hm := p.size
  have hl : 2^L < 2*m := by
    rw [p.bits]
    simpa using (exponent_bounds (show 2 ≤ m by omega) (by decide : 0 < 1)).2.2.2
  unfold K
  omega

theorem count_bound (p : Family m ℓ L z) (hL : 160 ≤ L) (limit : M^2 ≤ 2^L) :
    M*(64*26*4*285600^2*L^3) ≤ K m := by
  have h : (M*(factor*L^3))^2 ≤ (2^L)^2 := by
    rw [mul_pow,pow_two (2^L)]
    exact Nat.mul_le_mul limit (cubic hL)
  have le : M*(factor*L^3) ≤ 2^L := by
    by_contra! hgt
    exact h.not_gt (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0))
  exact le.trans (peak_lower p)

theorem threshold (p : Family m ℓ L z) (hL : 160 ≤ L)
    (limit : (M : ℝ) ≤ 2 ^ ((xi : ℝ)/(accuracy L : ℝ))) :
    (M : ℚ) ≤ (accuracy L)^2 * K m / (64*((26*L : ℕ) : ℚ)*4) := by
  have hh : (M : ℚ)*(64*26*4*285600^2*(L : ℚ)^3) ≤ K m := by
    exact_mod_cast count_bound p hL (square_limit limit)
  have := p.standard.pos
  unfold accuracy
  push_cast
  field_simp
  linarith

theorem small_request (b : Batch.Params) {N : ℕ} (hN : 0 < N)
    (limit : (b.M : ℚ) ≤ b.a^2 * N / (64*b.Q*4)) :
    4/(N : ℚ) ≤ b.u := by
  have := b.count
  have := b.queues
  unfold Batch.Params.u Batch.Params.B Batch.Params.W
  field_simp at limit ⊢
  linarith

theorem bound (p : Family m ℓ L z) (hL : 160 ≤ L) (hM : 0 < M)
    (limit : (M : ℝ) ≤ 2 ^ ((xi : ℝ)/(accuracy L : ℝ))) :
    4/(K m : ℚ) ≤ (params p.standard.pos hM).u :=
  small_request _ (by have := p.size; unfold K; omega) (threshold p hL limit)

theorem bound_params (p : Family m ℓ L z) (hL : 160 ≤ L)
    (b : Batch.Params) (ha : b.a = accuracy L) (hq : b.Q = 26*L)
    (limit : (b.M : ℝ) ≤ 2 ^ ((xi : ℝ)/(b.a : ℝ))) :
    4/(K m : ℚ) ≤ b.u := by
  apply small_request b (by have := p.size; unfold K; omega)
  rw [ha,hq]
  rw [ha] at limit
  exact threshold p hL limit

theorem small_family (ε : ℚ) (hε : 0 < ε) :
    ∃ m ℓ L z, Family m ℓ L z ∧ 160 ≤ L ∧ 0 < accuracy L ∧ accuracy L < ε ∧
      ((26*L : ℕ) : ℚ) ≤ 1/accuracy L := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨m,ℓ,L,z,hm,p⟩ := families (2^(max 160 n))
  have hl : max 160 n ≤ L := by
    have le : 2^(max 160 n) ≤ 2^L := hm.trans (by
      rw [p.bits]
      exact Nat.le_pow_clog (by decide) _)
    by_contra! h
    exact le.not_gt (Nat.pow_lt_pow_right (by decide) h)
  have pos := p.standard.pos
  refine ⟨m,ℓ,L,z,p,(le_max_left _ _).trans hl, accuracy_pos pos,?_,queues_le pos⟩
  have lt : 1/ε < (L : ℚ) := hn.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hl))
  rw [accuracy, div_lt_iff₀ (by positivity)]
  have h := (div_lt_iff₀ hε).mp lt
  linarith

theorem small_family_real (ε : ℝ) (hε : 0 < ε) :
    ∃ m ℓ L z, Family m ℓ L z ∧ 160 ≤ L ∧ 0 < accuracy L ∧ (accuracy L : ℝ) < ε ∧
      ((26*L : ℕ) : ℚ) ≤ 1/accuracy L := by
  obtain ⟨r,hr,lt⟩ := exists_rat_btwn hε
  obtain ⟨m,ℓ,L,z,p,hL,h₀,h₁,hq⟩ := small_family r (by exact_mod_cast hr)
  exact ⟨m,ℓ,L,z,p,hL,h₀,(Rat.cast_lt.mpr h₁).trans lt,hq⟩

end DSA.Hardness.Joining.Width
