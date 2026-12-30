/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Threshold

@[expose] public section

/-!
# Comparing a packing or a value using integer arithmetic

All comparisons use only the accuracy denominator, the known peak
and the returned numerators and denominators. A value estimate does
not need to include a packing.
-/

namespace DSA.Hardness

variable {ι : Type} {P : Prefix ι} {K d S A C : ℕ} {Y : Prop} {γ : ℝ}

/-- The two equivalent output formats for a value approximation. -/
def ValueEstimate (X : Instance ι) (ratio Z : ℝ) : Prop :=
  X.Feasible Z ∧ ∀ T, X.Feasible T → Z ≤ ratio*T

theorem estimate_iff {X : Instance ι} {y : ι → ℝ} {opt ratio Z : ℝ}
    (ho : X.Optimal y opt) (hr : 0 ≤ ratio) :
    ValueEstimate X ratio Z ↔ opt ≤ Z ∧ Z ≤ ratio*opt := by
  constructor
  · intro h
    exact ⟨ho.2 _ h.1,h.2 _ ⟨y,ho.1⟩⟩
  · rintro ⟨hl,hu⟩
    exact ⟨⟨y,ho.1.mono hl⟩,fun T h => hu.trans (mul_le_mul_of_nonneg_left (ho.2 T h) hr)⟩

theorem value_test {p : ℤ} {q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    ((p : ℝ) / q ≤ (1+1/(d : ℝ))*K) ↔
      (d : ℤ)*p ≤ ((d : ℤ)+1)*K*q := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have eq : (1+1/(d : ℝ))*K = ((d : ℝ)+1)*K/d := by
    rw [← div_mul_eq_mul_div,add_div,div_self hd'.ne']
  rw [eq,div_le_div_iff₀ (Nat.cast_pos.mpr hq) hd',mul_comm (p : ℝ)]
  norm_cast

structure OneCall (P : Prefix ι) (K d : ℕ) (Y : Prop) : Prop where
  positive : 0 < d
  peak_bound : K ≤ 2^d
  placement : Decodes P K d Y
  value : ∀ Z, ValueEstimate P.input (1+1/(d : ℝ)) Z → (Z ≤ (1+1/(d : ℝ))*K ↔ Y)

namespace OneCall

theorem packing (call : OneCall P K d Y) {y : ι → ℝ} {H : ℝ}
    (h : P.input.Approx (1+1/(d : ℝ)) y H) :
    H ≤ (1+1/(d : ℝ))*K ↔ Y :=
  call.value H ⟨⟨y,h.1⟩,h.2⟩

theorem integer_value (call : OneCall P K d Y) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : ValueEstimate P.input (1+1/(d : ℝ)) ((p : ℝ)/q)) :
    (d : ℤ)*p ≤ ((d : ℤ)+1)*K*q ↔ Y :=
  (value_test call.positive hq).symm.trans (call.value _ h)

end OneCall

theorem one_call [Fintype ι] (g : Triples.GridPadding.Gap P K γ Y (¬Y))
    (hs : 2 ≤ S) (hk : 2 ≤ K) (size : K ≤ S^A)
    (hc : A < C) (large : (A : ℝ) < C*γ) :
    let d := C*Nat.clog 2 S
    S ≤ 2^(d/C) ∧ 2^(d/C) < 2*S ∧ OneCall P K d Y := by
  intro d
  obtain ⟨hd,hpow,lo,hi,place⟩ := g.decision id id hs hk size hc large
  refine ⟨lo,hi,hd,hpow,place,?_⟩
  intro Z h
  constructor
  · intro test
    by_contra hn
    have sep := mul_lt_mul_of_pos_right (add_lt_add_right (separation hs hk size hc large).2 1)
      (Nat.cast_pos.mpr (by omega : 0 < K) : (0 : ℝ) < K)
    exact (not_lt_of_ge (g.reject hn _ h.1)) (test.trans_lt sep)
  · intro hy
    obtain ⟨y,hp⟩ := g.accept hy
    exact h.2 _ ⟨_,hp⟩

end DSA.Hardness
