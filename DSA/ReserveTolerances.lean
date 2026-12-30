/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveScales

/-!
# From representative tests to the two reserve tests

For a fixed step, contributions to each comparison are partitioned by
the scale of the most recent draw. For each such scale we use one test
at a representative slot. The two sides can each vary by at most S⁻³⁰
between the representative and the actual slot. The same fixing works
for every comparison covered in this way, even with repeated test indices.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {D S : ℕ}

theorem weight_ge_one (q : Fin D) : (1 : ℚ) ≤ weight q := by
  have h : (1 : ℚ) ≤ levels q := by
    unfold levels
    exact_mod_cast (show 1 ≤ D - q.val from Nat.sub_pos_of_lt q.isLt)
  unfold weight
  nlinarith

theorem tolerance {k : ℕ} (hS : 8 ≤ S) (hk : k ≤ S) (hd : D + 1 ≤ S) :
    (k : ℚ) * (1 / (S : ℚ)^120 + 2 / (S : ℚ)^30) ≤
      (1 / (S : ℚ))^4 / ((D : ℚ) + 1) := by
  have h : (8 : ℚ) ≤ S := by exact_mod_cast hS
  have hp : (0 : ℚ) < S := by linarith
  have hm : (1 : ℚ) ≤ S := by linarith
  have a : (1 : ℚ) / (S : ℚ)^120 ≤ 1 / (S : ℚ)^30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm (by decide))
  have b : (3 : ℚ) * k * ((D : ℚ) + 1) ≤ (S : ℚ)^26 := by
    calc
      _ ≤ (S : ℚ) * S * S :=
        mul_le_mul (mul_le_mul (by linarith) (by exact_mod_cast hk) (by positivity) hp.le)
          (by exact_mod_cast hd) (by positivity) (by positivity)
      _ = (S : ℚ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm (by decide)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add a le_rfl) (Nat.cast_nonneg k))
  rw [div_pow, one_pow, ← add_div, show (1 : ℚ) + 2 = 3 by norm_num]
  field_simp
  linarith

namespace Fixing.Collection

variable {G I V E J A X T : Type*}
  [Fintype I] [Fintype V] [Fintype A]

variable (C : Collection G V I E J A ℚ)

def observed (y : G → I → V) (b : E × J) : ℚ :=
  (∑ i, ∑ a, (C.terms b.1 b.2 i a).value (fun g => y g i)) / (Fintype.card I : ℚ)

def expected (b : E × J) : ℚ :=
  (∑ i, ∑ a, (C.terms b.1 b.2 i a).weight * (C.terms b.1 b.2 i a).upper) /
    (Fintype.card I : ℚ)

/-- Comparisons before and after the move to representative slots. The
first and second inequalities involve only changes in the left and right
sides respectively. They do not compare a draw to its expectation. -/
def Covered (y : G → I → V) (S p : ℕ) (lhs rhs : ℚ) : Prop :=
  ∃ (k : ℕ) (pick : Fin k → E × J), k ≤ p ∧
    lhs ≤ (∑ s, C.observed y (pick s)) + k / (S : ℚ)^30 ∧
    (∑ s, C.expected (pick s)) ≤ rhs + k / (S : ℚ)^30

def CoversSample (y : G → I → V) (S p : ℕ) (b : Sample ℚ X T D) : Prop :=
  (∀ u v q, u < q → reaches q v →
    C.Covered y S p (b.passing u v q) (b.exposure u v * (weight q / weight u))) ∧
  (∀ u v t, C.Covered y S p (b.oldIndex u v t) (rate u * b.exposure u v))

variable {C} {p : ℕ} {y : G → I → V}

theorem Covered.bound (hS : 8 ≤ S) (hp : p ≤ S) (hd : D+1 ≤ S)
    (hy : ∀ b, C.observed y b ≤ C.expected b + 1 / (S : ℚ)^120)
    {lhs rhs : ℚ} (h : C.Covered y S p lhs rhs) :
    lhs ≤ rhs + (1 / (S : ℚ))^4 / ((D : ℚ) + 1) := by
  obtain ⟨k,pick,hk,h₁,h₂⟩ := h
  have hs := sum_le_sum (s := univ) (fun s _ => hy (pick s))
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have ht := tolerance hS (hk.trans hp) hd
  simp only [div_eq_mul_inv] at h₁ h₂ hs ht ⊢
  linarith

theorem CoversSample.tests (hS : 8 ≤ S) (hp : p ≤ S) (hd : D+1 ≤ S)
    (hy : ∀ b, C.observed y b ≤ C.expected b + 1 / (S : ℚ)^120)
    {b : Sample ℚ X T D} (h : C.CoversSample y S p b) : WidthTests b ((1 / (S : ℚ))^4) where
  virtual u v q hu hv := by
    have hh := (h.1 u v q hu hv).bound hS hp hd hy
    apply (div_le_div_of_nonneg_right hh (weight_pos q).le).trans
    rw [add_div, show b.exposure u v * (weight q / weight u) / weight q =
      b.exposure u v / weight u by
        have hq := weight_pos (K := ℚ) q
        have hu := weight_pos (K := ℚ) u
        field_simp]
    exact add_le_add le_rfl (div_le_self (by positivity) (weight_ge_one q))
  old u v t := ((h.2 u v t).bound hS hp hd hy).trans
    (add_le_add le_rfl (div_le_self (by positivity) (by simp)))

variable (C) [Nonempty V] [Fintype G] [DecidableEq G] [DecidableEq I]
  [Fintype E] [Fintype J]

/-- Simultaneous width tests for every sample whose comparisons are
represented in a finite collection of row tests. -/
theorem width_tests (hS : 8 ≤ S) (hp : p ≤ S) (hd : D+1 ≤ S)
    (hrows : Fintype.card I = S^400)
    (hdeg : ∀ e, (C.groups e).card ≤ S^10)
    (hdep : ∀ g, (univ.filter fun e => g ∈ C.groups e).card ≤ S^10)
    (htests : Fintype.card J ≤ S^(2000*S)) :
    ∃ y : G → I → V, ∀ b : Sample ℚ X T D,
      C.CoversSample y S p b → WidthTests b ((1 / (S : ℚ))^4) := by
  obtain ⟨z,hz⟩ := C.estimates hS hrows hdeg hdep htests
  exact ⟨z,fun _ h => h.tests hS hp hd (fun t => hz t.1 t.2)⟩

end Fixing.Collection

end DSA.Reserve
