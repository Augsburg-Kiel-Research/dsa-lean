/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveConcentration

/-!
# Simultaneous estimates at the grid parameters

The concentration estimate over the finite products is weaker than the
exponential estimate in the manuscript. A block of S^242 rows already
gives a factor S by Bernoulli's inequality. There are S^158 such blocks,
which suffice to handle all tests and all factors spent during fixing.
Both directions of a two-sided test are counted.
-/

@[expose] public section

namespace DSA.Reserve.Fixing

open Finset

variable {K I V G E J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem amplification {S : ℕ} (hS : 8 ≤ S) :
    (↑(S^(S^158)) : K) ≤ (1 + (1 / (S : K)^120)^2 / 8)^(S^400) := by
  have hs : (8 : K) ≤ S := by exact_mod_cast hS
  have hp : (0 : K) < S := by linarith
  let t := (1 / (S : K)^120)^2 / 8
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : (S : K) ≤ (1 + t)^(S^242) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ t) (S^242))
    rw [Nat.cast_pow, show 242 = 120*2+2 by decide, pow_add, pow_mul]
    have aux (a : K) (ha : 0 < a) :
        (S : K) ≤ 1 + a^2 * (S : K)^2 * ((1/a)^2 / 8) := by
      have he : a^2 * (S : K)^2 * ((1/a)^2 / 8) = (S : K)^2 / 8 := by field_simp
      rw [he]
      nlinarith
    exact aux _ (by positivity)
  rw [Nat.cast_pow, show S^400 = S^242 * S^158 by rw [← pow_add], pow_mul]
  exact pow_le_pow_left₀ hp.le hb _

theorem test_count {S : ℕ} (hS : 8 ≤ S) :
    2 * S^(2000*S) * (S^10)^(S^10) < S^(S^158) := by
  have hp : 0 < S := by omega
  have h₁ : 2000 * S ≤ S^5 := by
    have h : 2000 ≤ S^4 := le_trans (by decide : 2000 ≤ 8^4) (Nat.pow_le_pow_left hS 4)
    exact (Nat.mul_le_mul_right S h).trans_eq (pow_succ S 4).symm
  have h₂ : 10 * S^10 ≤ S^12 := by
    have h : 10 ≤ S^2 := le_trans (by decide : 10 ≤ 8^2) (Nat.pow_le_pow_left hS 2)
    exact (Nat.mul_le_mul_right (S^10) h).trans_eq (pow_add S 2 10).symm
  have h₃ : 1 + 2000*S + 10*S^10 ≤ S^158 := by
    have hx := Nat.pow_le_pow_right hp (by decide : 5 ≤ 12)
    have hy : 1 ≤ S^12 := Nat.one_le_pow _ _ hp
    have hz : 3 * S^12 ≤ S^13 := by
      rw [Nat.mul_comm, pow_succ S 12]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (show 1 + 2000*S + 10*S^10 ≤ S^13 by omega).trans
      (Nat.pow_le_pow_right hp (by decide))
  calc
    _ < S * S^(2000*S) * (S^10)^(S^10) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
        (by positivity)
    _ = S^(1 + 2000*S + 10*S^10) := by
      rw [pow_add, pow_add, pow_one, pow_mul S 10 (S^10)]
    _ ≤ _ := Nat.pow_le_pow_right hp h₃

variable [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  [Fintype G] [DecidableEq G] [Fintype E] [Fintype J]

/-- Joint fixing of all events, for arbitrary numbers of groups and events.
The quantitative assumptions are local. -/
theorem System.simultaneous (B : System G (I → V) E)
    {ξ : K} (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    {k : ℕ} (hk : 0 < k) (hdeg : ∀ i, (B.scope i).card ≤ k)
    (hdep : ∀ g, (B.affected g).card ≤ k)
    (hroom : (Fintype.card J : K) * (k : K)^k < (1 + ξ^2/8)^Fintype.card I)
    (tests : ∀ i, Tests K G I V J ξ (B.bad i)) :
    ∃ x : G → I → V, ∀ i, B.bad i x = false := by
  apply B.avoid hk hdeg hdep
  intro i
  have ht := (tests i).union_bound hξ hξ'
  let n := Fintype.card (G → I → V)
  let a := (1 + ξ^2/8)^Fintype.card I
  have hn : (0 : K) < n := Nat.cast_pos.mpr Fintype.card_pos
  have ha : 0 < a := by unfold a; positivity
  have hlt : (failures (B.bad i) : K) * (k : K)^k < n := by
    apply lt_of_mul_lt_mul_right _ ha.le
    calc
      _ = (failures (B.bad i) * a) * (k : K)^k := by ring
      _ ≤ ((Fintype.card J : K) * n) * (k : K)^k :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = ((Fintype.card J : K) * (k : K)^k) * n := by ring
      _ < a * n := mul_lt_mul_of_pos_right hroom hn
      _ = _ := mul_comm _ _
  exact_mod_cast hlt

/-- At the grid parameters all local deviations can be avoided at once. -/
theorem System.grid (B : System G (I → V) E)
    {S : ℕ} (hS : 8 ≤ S) (hrows : Fintype.card I = S^400)
    (hdeg : ∀ i, (B.scope i).card ≤ S^10)
    (hdep : ∀ g, (B.affected g).card ≤ S^10)
    (htests : Fintype.card J ≤ 2 * S^(2000*S))
    (tests : ∀ i, Tests K G I V J (1 / (S : K)^120) (B.bad i)) :
    ∃ x : G → I → V, ∀ i, B.bad i x = false := by
  have hp : 0 < S := by omega
  have hs : (1 : K) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
  have he : 1 / (S : K)^120 ≤ 1 := one_div_le_one_div_of_le
    (by positivity) (one_le_pow₀ hs) |>.trans (by simp)
  have hlt := (Nat.mul_le_mul_right ((S^10)^(S^10)) htests).trans_lt (test_count hS)
  apply B.simultaneous (by positivity) he (by positivity) hdeg hdep _ tests
  rw [hrows]
  apply lt_of_lt_of_le _ (amplification hS)
  exact_mod_cast hlt

end DSA.Reserve.Fixing
