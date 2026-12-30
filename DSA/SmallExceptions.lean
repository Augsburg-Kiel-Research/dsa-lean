/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallMiss

@[expose] public section

/-!
# Counting exceptional denominator blocks

This gives an explicit bound for any family of disjoint blocks in
the relevant range having no multiple of a two-factor product.
-/
namespace DSA.Small
open Finset

private theorem numeric {e q u l m : ℝ} (he : 0 ≤ e) (hq : 0 < q)
    (hu : 0 < u) (hl : 0 < l)
    (h : e*u*(8*q^4)*m^2 ≤ 9 * (16*q^4)^2 * (80*u*l))
    (hm : u ≤ 96*l*m) (hu' : q ≤ 3*u) :
    e ≤ 2000000000*q^2*l^3 := by
  have hp := hu'.trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3))
  have hs := pow_le_pow_left₀ hq.le hp 2
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < u*(8*q^4)*q^2 by positivity)
  calc
    _ ≤ e * (u*(8*q^4)*(3*(96*l*m))^2) := by gcongr
    _ = e*u*(8*q^4)*m^2 * (288*l)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 1911029760*q^2*l^3 * (u*(8*q^4)*q^2) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem exceptional_count {q : ℕ} (hq : 2 ≤ q) {E : Finset ℕ}
    (hd : ∀ m ∈ E, m < 4*q^3) (hm : ∀ m ∈ E, Avoids q m) :
    E.card ≤ 2000000000*q^2*(q.log2+1)^3 := by
  have hp : 0 < q := by omega
  have hb (b : ℕ) (h : b ∈ products q) : 0 < b ∧ b ≤ 4*q^2 :=
    ⟨(pow_pos hp 2).trans_le (products_bounds b h).1,(products_bounds b h).2⟩
  have hs := spectrum_spaced (N := period q) hb (by unfold period; apply le_of_eq; ring)
  have he := ((lower_power hp hd hm).trans (weighted_bound hs _)).trans
    (mul_le_mul_of_nonneg_left (product_power hp (q/2)) (by positivity))
  unfold period at he
  push_cast at he
  have hu : (0:ℝ) < ↑(q/2) := by exact_mod_cast (show 0 < q/2 by omega)
  have hu' : (q:ℝ) ≤ 3*↑(q/2) := by exact_mod_cast (show q ≤ 3*(q/2) by omega)
  have h := numeric (Nat.cast_nonneg _) (by positivity) hu (by positivity)
    he (product_mean hp _) hu'
  exact_mod_cast h

end DSA.Small
