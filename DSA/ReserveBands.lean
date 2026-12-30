/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTail

/-!
# Summing the conditional bounds for the forbidden bands

For disjoint envelopes let h(u) be the total height tested at minimum
threshold u. We use summation by parts. The increase of the charge rate at
q is at most 1/W(q). The resulting sum of tail charges is at most 2D/W(first).
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K X T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

theorem rate_increment (u v : Fin D) (hs : u.val = v.val + 1) :
    rate (K := K) u ≤ rate v + 1 / weight u := by
  have hp := levels_pos (K := K) u
  have h : levels (K := K) v = levels u + 1 := by
    unfold levels
    rw [show D - v.val = D - u.val + 1 by omega, Nat.cast_add, Nat.cast_one]
  change 2 / (levels u + 1 : K) ≤ 2 / (levels v + 1) + 1 / weight u
  rw [h, weight]
  field_simp
  linarith

theorem rate_prefix (u : Fin D) :
    rate (K := K) u ≤ 2 / (D + 1 : K) + ∑ q, if q ≤ u then 1 / weight q else 0 := by
  obtain ⟨i,hi⟩ := u
  induction i with
  | zero =>
    have hp : (0 : K) ≤ ∑ q, if q ≤ (⟨0,hi⟩ : Fin D) then 1 / weight q else 0 := by
      refine sum_nonneg fun q _ => ?_
      split
      · exact div_nonneg zero_le_one (weight_pos q).le
      · exact le_rfl
    simpa [rate] using le_add_of_nonneg_right (a := 2 / (D + 1 : K)) hp
  | succ n ih =>
    let u : Fin D := ⟨n+1,hi⟩
    let v : Fin D := ⟨n,by omega⟩
    have split_sum : (∑ q, if q ≤ u then 1 / (weight q : K) else 0) =
        (∑ q, if q ≤ v then 1 / weight q else 0) + 1 / weight u := by
      have pair (q : Fin D) :
          (if q ≤ u then 1 / (weight q : K) else 0) =
            (if q ≤ v then 1 / weight q else 0) + (if q = u then 1 / weight q else 0) := by
        by_cases h : q = u
        · subst q
          simp [u, v]
        · have eq : q ≤ u ↔ q ≤ v := by
            have hne : q.val ≠ n+1 := fun eq => h (Fin.ext eq)
            change q.val ≤ n+1 ↔ q.val ≤ n
            omega
          simp [h, eq]
      simp_rw [pair, sum_add_distrib]
      simp
    rw [split_sum, ← add_assoc]
    exact (rate_increment u v rfl).trans (add_le_add (ih v.isLt) le_rfl)

/-- Total height of all tested envelopes with minimum threshold at least q. -/
def upperMass (h : Fin D → K) (q : Fin D) := ∑ u, if q ≤ u then h u else 0

/-- Summation by parts using a one-sided bound on each increment. -/
theorem conditional_sum (h : Fin D → K) (hn : ∀ u, 0 ≤ h u) :
    (∑ u, rate u * h u) ≤
      2 / (D + 1 : K) * (∑ u, h u) + ∑ q, upperMass h q / weight q := by
  apply (sum_le_sum (s := univ) (fun u _ =>
    mul_le_mul_of_nonneg_right (rate_prefix (K := K) u) (hn u))).trans
  simp_rw [add_mul, sum_mul]
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro q _
  unfold upperMass
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro u _
  split <;> simp [mul_comm]

/-- End of the conditional charge estimate. No bound depending on the
number of time scales is needed here. -/
theorem band_sum {first : Fin D} (hf : first.val = 0)
    (h : Fin D → K) (hn : ∀ u, 0 ≤ h u) (h₁ : ∑ u, h u ≤ 1)
    (ht : ∀ q, upperMass h q / weight q ≤ 2 / weight first) :
    (∑ u, rate u * h u) ≤ 6 / (D + 1 : K) := by
  apply (conditional_sum h hn).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (sum_le_sum (s := univ) (fun q _ => ht q))).trans
  have hD : 0 < (D : K) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt first.isLt)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weight,
    levels, hf, Nat.sub_zero]
  apply le_of_eq
  field_simp
  ring

/-- Once the tested envelopes with threshold ≥ q lie in the counted set at
q, the conditional charges cost at most 6/(D+1). Only sampling deviations
are still to be added to pass to actual charges. -/
theorem Sample.Run.band [Fintype X] [Fintype T] [Nonempty T]
    {first : Fin D} (hf : first.val = 0)
    {allowed : Fin D → X → Prop} {S : K} (hS : (D : K) + 1 ≤ S)
    {path : List (Sample K X T D × T)} (hlen : (path.length : K) ≤ S)
    (hr : Sample.Run allowed ((1/S) ^ 4) (initial first) path)
    (h : Fin D → K) (hn : ∀ u, 0 ≤ h u)
    (ht : ∀ q, upperMass h q ≤ Sample.counted q path) :
    (∑ u, rate u * h u) ≤ 6 / (D + 1 : K) := by
  have h₁ : ∑ u, h u ≤ 1 := by
    have hall (u : Fin D) : first ≤ u := Fin.le_def.mpr (by rw [hf]; omega)
    simpa [upperMass, hall, Sample.counted, hf] using ht first
  apply band_sum hf h hn h₁
  intro q
  exact (div_le_div_of_nonneg_right (ht q) (weight_pos q).le).trans (hr.tail q hf hS hlen)

end DSA.Reserve
