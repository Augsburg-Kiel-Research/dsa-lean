/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSharpPointwise

@[expose] public section

/-!
# Products in a dyadic interval

Bounding the total GCD over an arbitrary set in [1,n] by counting
common divisors. The dyadic blocks cost at most n² each. This will
be used both to count distinct products and in the variance estimate.
-/
namespace DSA.Small
open Finset

def multiples (S : Finset ℕ) (d : ℕ) := S.filter fun i => d ∣ i

variable {S : Finset ℕ} {n a b d : ℕ}

theorem count_dvd (hs : ∀ i ∈ S, 0 < i ∧ i ≤ n) (hd : 0 < d) :
    (multiples S d).card ≤ n / d := by
  rw [← card_range (n/d)]
  apply card_le_card_of_injOn (fun i => i/d - 1)
  · intro i hi
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hi
    obtain ⟨hp,hq⟩ := hs i hi
    have hh : i / d ≤ n / d := Nat.div_le_div_right hq
    have hpos : 0 < i / d := Nat.div_pos (Nat.le_of_dvd hp hdiv) hd
    exact mem_range.mpr (show i/d - 1 < n/d by omega)
  · intro i hi j hj he
    obtain ⟨hi,hd₁⟩ := mem_filter.mp hi
    obtain ⟨hj,hd₂⟩ := mem_filter.mp hj
    have hi' : 0 < i / d := Nat.div_pos (Nat.le_of_dvd (hs i hi).1 hd₁) hd
    have hj' : 0 < j / d := Nat.div_pos (Nat.le_of_dvd (hs j hj).1 hd₂) hd
    dsimp only at he
    exact (Nat.mul_div_cancel' hd₁).symm.trans ((congrArg (d * ·)
      (show i/d = j/d by omega)).trans (Nat.mul_div_cancel' hd₂))

theorem dyadic_gcd_block (n k : ℕ) :
    ∑ i ∈ range (2^k), (i+1)*(n/(i+1))^2 ≤ n^2 * (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add,Nat.mul_succ (n^2)]
    apply Nat.add_le_add ih
    let m := 2^k
    have hp : 0 < m := by unfold m; positivity
    have bound (i : ℕ) (_ : i ∈ range m) :
        (m+i+1) * (n/(m+i+1))^2 ≤ n * (n/m) := by
      rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_div_le _ _)
        (Nat.div_le_div_left (by omega) hp)
    apply (sum_le_card_nsmul _ _ _ bound).trans
    rw [smul_eq_mul,card_range,mul_left_comm,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem gcd_total (hs : ∀ i ∈ S, 0 < i ∧ i ≤ n) (k : ℕ) (hn : n ≤ 2^k) :
    ∑ i ∈ S, ∑ j ∈ S, i.gcd j ≤ n^2*(k+1) := by
  let f (i j r : ℕ) := if (r+1) ∣ i then if (r+1) ∣ j then r+1 else 0 else 0
  have point (i : ℕ) (hi : i ∈ S) (j : ℕ) :
      i.gcd j ≤ ∑ r ∈ range (2^k), f i j r := by
    have hd := Nat.gcd_dvd_left i j
    have hg := Nat.gcd_pos_of_pos_left j (hs i hi).1
    have hb := (Nat.le_of_dvd (hs i hi).1 hd).trans ((hs i hi).2.trans hn)
    have h := single_le_sum (f := f i j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show i.gcd j - 1 < 2^k by omega))
    simpa [f,Nat.sub_add_cancel hg,hd,Nat.gcd_dvd_right] using h
  refine le_trans (sum_le_sum (fun i hi => sum_le_sum (fun j _ => point i hi j))) ?_
  simp_rw [show ∀ i, ∑ j ∈ S, ∑ r ∈ range (2^k), f i j r =
      ∑ r ∈ range (2^k), ∑ j ∈ S, f i j r from fun i => sum_comm]
  rw [sum_comm]
  apply le_trans _ (dyadic_gcd_block n k)
  apply sum_le_sum
  intro r _
  let M := multiples S (r+1)
  have he (i : ℕ) : ∑ j ∈ S, f i j r = if r+1 ∣ i then M.card*(r+1) else 0 := by
    by_cases h : r+1 ∣ i
    · simp [f,h,← sum_filter,M,multiples]
    · simp [f,h]
  simp_rw [he]
  rw [← sum_filter,sum_const,smul_eq_mul,pow_two]
  have hb : M.card ≤ n / (r+1) := count_dvd hs (by omega)
  change M.card * (M.card * (r+1)) ≤ _
  rw [← mul_assoc,mul_comm _ (r+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)

end DSA.Small
