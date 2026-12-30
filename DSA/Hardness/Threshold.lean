/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Transfer
public import DSA.Hardness.GridGap

@[expose] public section

/-!
# Integer tests for the array reductions

A single comparison of integer products per request suffices, even
when the returned bound on the height has slack.
-/

namespace DSA.Hardness

variable {ι : Type} {X : Instance ι} {Y : Prop} {K : ℕ} {G : ℝ}

theorem integer_threshold {d : ℕ} (hd : 0 < d)
    (hsep : (1 + 1 / (d : ℝ))*K < G)
    (hY : Y → X.Feasible K)
    (hno : ¬Y → ∀ T, X.Feasible T → G ≤ T)
    {h : ι → ℕ} (hh : ∀ i, X.height i = h i)
    {p : ι → ℤ} {q : ι → ℕ} (hq : ∀ i, 0 < q i) {H : ℝ}
    (hout : X.Approx (1 + 1 / (d : ℝ)) (fun i => (p i : ℝ) / q i) H) :
    (∀ i, (d : ℤ) * p i ≤ (((d : ℤ) + 1) * K - (d : ℤ) * h i) * q i) ↔ Y := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he : (1 + 1 / (d : ℝ)) * K = ((d : ℝ) + 1) * K / d := by
    rw [← div_mul_eq_mul_div, add_div, div_self hd'.ne']
  have test (i : ι) :
      (d : ℤ) * p i ≤ (((d : ℤ) + 1) * K - (d : ℤ) * h i) * q i ↔
      (p i : ℝ) / q i + X.height i ≤ (1 + 1 / (d : ℝ)) * K := by
    rw [hh i, Rat.cast_natCast, he, le_div_iff₀ hd', mul_comm _ (d : ℝ), mul_add,
      ← le_sub_iff_add_le, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (hq i))]
    norm_cast
  constructor
  · intro htest
    by_contra hn
    have hf : X.Feasible ((1 + 1 / (d : ℝ)) * K) :=
      ⟨_, by
        refine ⟨?_, hout.1.bottom, fun i => (test i).mp (htest i), hout.1.sep⟩
        exact mul_nonneg (by positivity) (Nat.cast_nonneg K)⟩
    exact (not_lt_of_ge (hno hn _ hf)) hsep
  · intro hy i
    exact (test i).mpr ((hout.1.top i).trans (hout.2 _ (hY hy)))

def Decodes (P : Prefix ι) (K d : ℕ) (Y : Prop) : Prop :=
  ∀ (p : ι → ℤ) (q : ι → ℕ), (∀ i, 0 < q i) → ∀ H,
    P.input.Approx (1 + 1 / (d : ℝ)) (fun i => (p i : ℝ) / q i) H →
    ((∀ i, (d : ℤ) * p i ≤ (((d : ℤ) + 1) * K - (d : ℤ) * P.height i) * q i) ↔ Y)

theorem decodes {d : ℕ} (P : Prefix ι) (hd : 0 < d)
    (hsep : (1 + 1 / (d : ℝ))*K < G)
    (hy : Y → ∃ y, P.Packed y K)
    (hn : ¬Y → ∀ T, P.input.Feasible T → G ≤ T) : Decodes P K d Y := by
  intro p q hq H out
  apply integer_threshold hd hsep _ hn P.integral hq out
  intro h
  obtain ⟨y,hp⟩ := hy h
  exact ⟨_,hp⟩

namespace Triples.GridPadding.Gap
variable {S A C : ℕ} {γ : ℝ} {yes no : Prop} [Fintype ι] {P : Prefix ι}

theorem decision (g : Gap P K γ yes no)
    (hy : Y → yes) (hn : ¬Y → no)
    (hs : 2 ≤ S) (hk : 2 ≤ K) (size : K ≤ S ^ A)
    (hc : A < C) (large : (A : ℝ) < C * γ) :
    let d := C * Nat.clog 2 S
    0 < d ∧ K ≤ 2^d ∧ S ≤ 2^(d/C) ∧ 2^(d/C) < 2*S ∧ Decodes P K d Y := by
  obtain ⟨hd,_,lo,hi⟩ := exponent_bounds hs (Nat.zero_lt_of_lt hc)
  obtain ⟨hpow,sep⟩ := separation hs hk size hc large
  exact ⟨hd,hpow,lo,hi,decodes P hd
    (mul_lt_mul_of_pos_right (add_lt_add_right sep 1) (Nat.cast_pos.mpr (by omega : 0 < K)))
    (fun h => g.accept (hy h)) (fun h => g.reject (hn h))⟩

end Triples.GridPadding.Gap
end DSA.Hardness
