/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallVariance

@[expose] public section

/-!
# Empty blocks force large energy

Use u = ⌊q/2⌋ samples in each empty block. For each such sample t,
the first half of the summation indices j gives ordered pairs (j+t,j)
in the support of the triangular weight.
-/
namespace DSA.Small
open Finset
noncomputable section

def Avoids (q m : ℕ) := ∀ b ∈ products q, ∀ k, m*q ≤ k → k < m*q+q → ¬ b ∣ k

def sample (q m r : ℕ) := m*q + (q/2+r)

variable {q r s m k : ℕ}

theorem sample_bounds (h : r < q/2) :
    m*q + q/2 ≤ sample q m r ∧ sample q m r < m*q+q := by
  unfold sample
  omega

theorem sample_inj (h : r < q/2) (h' : s < q/2) (he : sample q m r = sample q k s) :
    m = k ∧ r = s := by
  have hm := sample_bounds (m := m) h
  have hk := sample_bounds (m := k) h'
  rcases lt_trichotomy m k with hl | rfl | hg
  · have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at this
    omega
  · simp [sample] at he
    exact ⟨rfl,he⟩
  · have := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at this
    omega

theorem sample_miss (hm : Avoids q m) (hr : r < q/2) :
    Miss (products q) (q/2) (sample q m r) := by
  intro b hb j hj hdiv
  have h := sample_bounds (m := m) hr
  apply hm b hb (sample q m r - j) (by omega) (by omega)
  exact_mod_cast (show (b:ℤ) ∣ (↑(sample q m r - j):ℤ) by rw [Int.ofNat_sub (by omega)]; exact hdiv)

def pair (q : ℕ) (p : ℕ × ℕ × ℕ) := (sample q p.1 p.2.1 + p.2.2,p.2.2)
def tests (q : ℕ) (E : Finset ℕ) := E ×ˢ (range (q/2) ×ˢ range (8*q^4))
def period (q : ℕ) := 16*q^4

variable {E : Finset ℕ}

theorem pair_inj (q : ℕ) (E : Finset ℕ) : Set.InjOn (pair q) ↑(tests q E) := by
  rintro ⟨m,r,j⟩ h₁ ⟨k,s,i⟩ h₂ h
  simp only [tests,mem_coe,mem_product,mem_range] at h₁ h₂
  simp only [pair,Prod.mk.injEq] at h
  obtain ⟨h,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := sample_inj h₁.2.1 h₂.2.1 (Nat.add_right_cancel h)
  rfl

theorem pair_small (hd : ∀ m ∈ E, m < 4*q^3) :
    (tests q E).image (pair q) ⊆ range (period q) ×ˢ range (period q) := by
  intro p hp
  obtain ⟨⟨m,r,j⟩,hm,rfl⟩ := mem_image.mp hp
  simp only [tests,mem_product,mem_range] at hm
  have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (hd m hm.1))
  rw [Nat.succ_mul, mul_assoc 4, ← pow_succ, show 3+1 = (4:ℕ) by decide] at h
  have := sample_bounds (m := m) hm.2.1
  simp only [pair,period,mem_product,mem_range]
  omega

theorem lower_power (hq : 0 < q) (hd : ∀ m ∈ E, m < 4*q^3) (hm : ∀ m ∈ E, Avoids q m) :
    (E.card:ℝ) * (↑(q/2):ℝ) * (8*(q:ℝ)^4) * mean (products q) (q/2)^2 ≤
      ∑ i ∈ range (period q), ∑ j ∈ range (period q),
        ‖signal (spectrum (products q)) (coeff (products q) (q/2)) (i-j:ℚ)‖^2 := by
  let f (z : ℕ × ℕ) :=
    ‖signal (spectrum (products q)) (coeff (products q) (q/2)) (z.1-z.2:ℚ)‖^2
  have hp (b : ℕ) (hb : b ∈ products q) : 0 < b := (pow_pos hq 2).trans_le (products_bounds b hb).1
  have he (z : ℕ × ℕ × ℕ) (hz : z ∈ tests q E) :
      f (pair q z) = mean (products q) (q/2)^2 := by
    obtain ⟨m,r,j⟩ := z
    simp only [tests,mem_product,mem_range] at hz
    simp only [pair,f,Nat.cast_add,add_sub_cancel_right]
    exact signal_mean hp (sample_miss (hm m hz.1) hz.2.1)
  apply le_trans _ (le_of_eq (sum_product (range (period q)) (range (period q)) f))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (pair_small hd) (fun _ _ _ => sq_nonneg _))
  rw [sum_image (pair_inj q E),sum_congr rfl he]
  simp [tests,mul_assoc]

end
end DSA.Small
