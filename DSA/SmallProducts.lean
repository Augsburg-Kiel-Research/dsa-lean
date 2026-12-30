/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallDivisors

@[expose] public section

/-!
# Counting distinct products of two factors from [q,2q)

For fixed first factors c,e the number of equal-product pairs is
at most twice their GCD. Cauchy–Schwarz then gives the desired lower
bound without any estimates about primes.
-/
namespace DSA.Small
open Finset

def factors (q : ℕ) := (range q).image (q + ·)
def value (x : ℕ × ℕ) := x.1 * x.2
def products (q : ℕ) := (factors q ×ˢ factors q).image value

variable {q a b c d : ℕ}

theorem mem_factors : a ∈ factors q ↔ q ≤ a ∧ a < 2*q := by
  simp only [factors,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · rintro ⟨h,h'⟩
    exact ⟨a-q,by omega,by omega⟩

theorem factors_size (q : ℕ) : (factors q).card = q := by
  rw [factors,card_image_of_injective _ (fun i j he => Nat.add_left_cancel he),card_range]

theorem factors_bounds (_hq : 0 < q) (i : ℕ) (hi : i ∈ factors q) :
    0 < i ∧ i ≤ 2*q := by
  have := mem_factors.mp hi
  omega

theorem mem_products : a ∈ products q ↔ ∃ c ∈ factors q, ∃ d ∈ factors q, c*d = a := by
  simp [products,mem_image,value]
  exact ⟨fun ⟨c,d,⟨hc,hd⟩,he⟩ => ⟨c,hc,d,hd,he⟩, fun ⟨c,hc,d,hd,he⟩ => ⟨c,d,⟨hc,hd⟩,he⟩⟩

theorem products_bounds (i : ℕ) (hi : i ∈ products q) : q^2 ≤ i ∧ i ≤ 4*q^2 := by
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_products.mp hi
  obtain ⟨hc₁,hc₂⟩ := mem_factors.mp hc
  obtain ⟨hd₁,hd₂⟩ := mem_factors.mp hd
  rw [pow_two]
  exact ⟨Nat.mul_le_mul hc₁ hd₁,(Nat.mul_le_mul hc₂.le hd₂.le).trans_eq (by ring)⟩

theorem div_gcd (ha : 0 < a) (he : a*b = c*d) : c/a.gcd c ∣ b := by
  have hg := Nat.gcd_pos_of_pos_left c ha
  apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),he]
  exact dvd_mul_right _ _

theorem pair_count (hq : 0 < q) (ha : a ∈ factors q) (hc : c ∈ factors q) :
    ∑ b ∈ factors q, ∑ d ∈ factors q, (if a*b = c*d then 1 else 0 : ℕ) ≤ 2*a.gcd c := by
  have ha' := (factors_bounds hq _ ha).1
  have hc' := (factors_bounds hq _ hc).1
  let g := a.gcd c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha'
  have hg' : g ∣ c := Nat.gcd_dvd_right a c
  have hd := Nat.div_pos (Nat.le_of_dvd hc' hg') hg
  have hh (t : ℕ) (ht : t ∈ factors q) :
      ∑ d ∈ factors q, (if a*t = c*d then 1 else 0 : ℕ) ≤ if c/g ∣ t then 1 else 0 := by
    by_cases h : c/g ∣ t
    · rw [ite_eq_left h,sum_boole,Nat.cast_id]
      apply card_le_one.mpr
      intro i hi j hj
      exact Nat.eq_of_mul_eq_mul_left hc'
        ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    · rw [ite_eq_right h]
      exact le_of_eq (sum_eq_zero fun d _ => ite_eq_right fun he => h (div_gcd ha' he))
  apply (sum_le_sum hh).trans
  rw [sum_boole,Nat.cast_id]
  apply (count_dvd (factors_bounds hq) hd).trans
  apply Nat.le_of_mul_le_mul_left _ hd
  apply (Nat.mul_div_le _ _).trans
  rw [mul_left_comm, mul_comm _ g, Nat.mul_div_cancel' hg']
  exact Nat.mul_le_mul_left _ (mem_factors.mp hc).1

def rep (S : Finset (ℕ × ℕ)) (k : ℕ) := (S.filter fun x => value x = k).card

theorem energy (hq : 0 < q) :
    ∑ k ∈ products q, rep (factors q ×ˢ factors q) k ^ 2 ≤ 24*q^2*(q.log2+1) := by
  let S := factors q
  let F := S ×ˢ S
  let f (x y : ℕ × ℕ) := if value y = value x then (1:ℕ) else 0
  have hf : ∀ x ∈ F, value x ∈ products q := fun _ hx => mem_image_of_mem value hx
  have he : ∑ k ∈ products q, rep F k ^ 2 = ∑ x ∈ F, ∑ y ∈ F, f x y := by
    rw [← sum_fiberwise_of_maps_to hf (fun x => ∑ y ∈ F, f x y)]
    apply sum_congr rfl
    intro k _
    rw [pow_two,rep,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    simp [f,sum_boole,(mem_filter.mp hx).2]
  rw [he,sum_product]
  have hb (x : ℕ × ℕ) : ∑ y ∈ F, f x y = ∑ c ∈ S, ∑ d ∈ S, f x (c,d) :=
    sum_product S S _
  simp_rw [hb]
  have hp (a : ℕ) (ha : a ∈ S) :
      ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, f (a,b) (c,d) ≤ ∑ c ∈ S, 2 * a.gcd c := by
    rw [sum_comm]
    apply sum_le_sum
    intro c hc
    simpa only [f,value,eq_comm] using pair_count hq ha hc
  apply (sum_le_sum hp).trans
  simp_rw [← mul_sum]
  have hu : 2*q ≤ 2^(q.log2+2) := by
    rw [pow_succ 2 (q.log2+1),mul_comm]
    exact Nat.mul_le_mul_right _ Nat.lt_log2_self.le
  apply (Nat.mul_le_mul_left 2 (gcd_total (factors_bounds hq) _ hu)).trans
  ring_nf
  omega

theorem products_size (hq : 0 < q) :
    q^2 ≤ (products q).card * (24*(q.log2+1)) := by
  let F := factors q ×ˢ factors q
  have hf : ∀ x ∈ F, value x ∈ products q := fun _ hx => mem_image_of_mem value hx
  have hr : ∑ k ∈ products q, rep F k = q^2 := by
    simpa [rep,F,factors_size,pow_two] using sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  have hs : (q^2)^2 ≤ (products q).card * ∑ k ∈ products q, rep F k ^ 2 := by
    simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,hr] using
      sum_mul_sq_le_sq_mul_sq (products q) (fun _ => (1:ℕ)) (rep F)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hq 2)
  rw [← pow_two]
  exact hs.trans ((Nat.mul_le_mul_left _ (energy hq)).trans_eq (by ring))

end DSA.Small
