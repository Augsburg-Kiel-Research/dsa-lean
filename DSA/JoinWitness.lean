/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinLower

@[expose] public section

/-!
# An unconditional certificate from the two sweeps

The factor on the normalized instance is (1+10a) U/D₀. If the
two optima are too far apart, the state sequence contains a
single operation witnessing the required relative increase.
-/
namespace DSA.Join.BatchPair
open Finset Batch Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} (R : Queues X p κ)

theorem peak_eq : (upper R).peak = (lower R).peak :=
  (grouping (upper R) (tag R) (initial R)).peak

theorem opt_low (hx : X.peak = 1) : 1 ≤ opt (lower R) := by
  apply le_trans _ (peak_le_opt (lower R))
  rw [← peak_eq]
  exact_mod_cast hx ▸ expansion_peak (expand R)

theorem bounded (hc : Queue.Compatible X R.tag) (hx : X.peak = 1)
    (hm : 4/p.a ≤ (p.M:ℚ)) :
    opt (lower R) ≤ (1+10*(p.a:ℝ))*opt X := by
  have ha := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  exact (div_le_iff₀' (by positivity)).mp (pair_lower R hc hx hm).1

theorem certificate_bound (hc : Queue.Compatible X R.tag) (hx : X.peak = 1)
    (hm : 4/p.a ≤ (p.M:ℚ)) :
    opt (upper R) ≤ ((1+10*(p.a:ℝ))*opt (upper R)/opt (lower R))*opt X := by
  have h₀ := zero_lt_one.trans_le (opt_low R hx)
  have h₁ := zero_le_one.trans (opt_low R hx)
  have h₂ : 0 ≤ opt (upper R) := h₁.trans (grouping _ _ _).monotone
  rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
  linarith [mul_le_mul_of_nonneg_left (bounded R hc hx hm) h₂]

/-- Every witness has the advertised normalized peak range and R.
Its states are exponents of the same two integer sweeps. -/
theorem certificate (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    opt (upper R) ≤ (1+(p.a:ℝ))*opt (lower R) ∨
    ∃ e g i, e ≤ initial R ∧ ∃ hs : Next (upper R) (tag R) e g i,
      let hp := each_pos (upper R) (tag R) e i
      let A := normalized (upper R) (tag R) e hp
      let B := normalized (upper R) (tag R) g hp
      Operation A B (hs.1.parent (tag R)) (label (tag R) g) (tag R i)
        (128*p.Q/p.a^3) ∧
      p.a*p.M/2 ≤ A.peak ∧ A.peak ≤ 4/half p ∧
      (p.a:ℝ)/(p.Q*depth p) < (opt B-opt A)/A.peak := by
  rcases (plan R hc hx).certificate (Rat.cast_pos.mpr p.pos)
    (Nat.mul_pos p.queues (depth_pos p)) (steps R) with h|⟨e,g,i,he,hs,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨e,g,i,he,hs,?_⟩
    simpa only [ratio,min_peak,Nat.cast_mul] using h

theorem certificate_ratio {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/100) :
    (1+32*a)*(1+10*a)*(1+a) ≤ 1+128*a := by
  have hh : (1+32*a)*(1+10*a) ≤ 1+46*a := by nlinarith
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+a)).trans (by nlinarith)

theorem certificate_good (hc : Queue.Compatible X R.tag) (hx : X.peak = 1)
    (hm : 4/p.a ≤ (p.M:ℚ)) (hg : opt (upper R) ≤ (1+(p.a:ℝ))*opt (lower R)) :
    (1+32*(p.a:ℝ))*opt (upper R) ≤ (1+128*(p.a:ℝ))*opt X := by
  have ha := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  have ha' : (p.a:ℝ) ≤ 1/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim
  have hh : 1 ≤ opt X := by simpa [hx] using peak_le_opt X
  apply (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left
    (bounded R hc hx hm) (by positivity))) (by positivity)).trans
  linarith [mul_le_mul_of_nonneg_right (certificate_ratio ha.le ha') (zero_le_one.trans hh)]

end DSA.Join.BatchPair
