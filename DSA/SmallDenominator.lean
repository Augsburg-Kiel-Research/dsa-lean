/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallExceptions

@[expose] public section

/-!
# Constructing a factorization in each denominator block

The candidate pair is the first pair whose product has a multiple
in the desired block. We take the last such multiple, found by integer
division from the right endpoint. A failed search uses (q,1).
-/
namespace DSA.Small
open Finset

abbrev Pair := ℕ × ℕ
abbrev Triple := ℕ × Pair

def interval (q : ℕ) := (List.range q).map (q + ·)

def options (q : ℕ) := (interval q).flatMap fun c => (interval q).map fun d => (c,d)

def top (q m : ℕ) := m*q + q - 1

def factor (q m : ℕ) (p : Pair) : ℕ := top q m / value p

def possible (q m : ℕ) (p : Pair) := decide (m*q ≤ factor q m p * value p)

def choices (q m : ℕ) := (options q).filter (possible q m)

def pick (q m : ℕ) := (choices q m).headD (q,1)

def select (q m : ℕ) : Triple := (factor q m (pick q m),pick q m)

def denominator (q m : ℕ) := (select q m).1 * value (select q m).2

def domain (q : ℕ) := (range (4*q^3)).filter fun m => 2*q^3-1 ≤ m ∧ m ≤ 4*q^3-2

def exceptions (q : ℕ) := (domain q).filter fun m => choices q m = []

variable {q m i : ℕ} {p : Pair}

theorem mem_interval : i ∈ interval q ↔ i ∈ factors q := by
  simp [interval,factors]

theorem mem_options : p ∈ options q ↔ p.1 ∈ factors q ∧ p.2 ∈ factors q := by
  rcases p with ⟨c,d⟩
  simp [options,mem_interval]

theorem no_multiple (h : choices q m = []) : Avoids q m := by
  intro b hb k hl hu hd
  obtain ⟨c,hc,d,hd',rfl⟩ := mem_products.mp hb
  have he : c*d * (k / (c*d)) ≤ c*d * (top q m / (c*d)) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (show k ≤ top q m by unfold top; omega))
  rw [Nat.mul_div_cancel' hd,mul_comm] at he
  have hm : (c,d) ∈ choices q m :=
    List.mem_filter.mpr ⟨mem_options.mpr ⟨hc,hd'⟩,decide_eq_true (hl.trans he)⟩
  simp [h] at hm

theorem exceptions_size (hq : 2 ≤ q) :
    (exceptions q).card ≤ 2000000000*q^2*(q.log2+1)^3 :=
  exceptional_count hq (fun _ hm => mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1)
    (fun _ hm => no_multiple (mem_filter.mp hm).2)

theorem mem_domain : m ∈ domain q ↔ 2*q^3-1 ≤ m ∧ m ≤ 4*q^3-2 ∧ m < 4*q^3 := by
  simp only [domain,mem_filter,mem_range]
  tauto

theorem choices_head (h : choices q m ≠ []) : pick q m ∈ choices q m := by
  unfold pick
  cases he : choices q m with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem fallback (hq : 0 < q) (h : choices q m = []) : select q m = (m,q,1) := by
  have hh : top q m / q = m := by
    apply le_antisymm
    · have hlt : top q m / q < m+1 := by
        rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,top]
        omega
      omega
    · exact (Nat.le_div_iff_mul_le hq).mpr (by unfold top; omega)
  simp [select,pick,h,factor,value,hh]

theorem regular (h : choices q m ≠ []) :
    (select q m).2.1 ∈ factors q ∧ (select q m).2.2 ∈ factors q :=
  mem_options.mp (List.mem_filter.mp (choices_head h)).1

theorem block (hq : 0 < q) (m : ℕ) :
    m*q ≤ denominator q m ∧ denominator q m < m*q+q := by
  by_cases h : choices q m = []
  · rw [denominator,fallback hq h]
    simp [value,hq]
  have hl := of_decide_eq_true (List.mem_filter.mp (choices_head h)).2
  have hu := Nat.div_mul_le_self (top q m) (value (pick q m))
  exact ⟨hl,hu.trans_lt (by unfold top; omega)⟩

theorem positive (hq : 2 ≤ q) (hm : m ∈ domain q) :
    0 < (select q m).1 ∧ 0 < (select q m).2.1 ∧ 0 < (select q m).2.2 := by
  have hq' : 0 < q := by omega
  have hm' : 0 < m := by
    have := (mem_domain.mp hm).1
    have := pow_pos hq' 3
    omega
  have hp := (Nat.mul_pos hm' hq').trans_le (block hq' m).1
  unfold denominator value at hp
  exact ⟨Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hp),
    Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hp)⟩

theorem regular_bound (hq : 2 ≤ q) (hm : m ∈ domain q) (he : m ∉ exceptions q) :
    (select q m).1 ≤ 4*q^2 ∧ (select q m).2.1 ∈ factors q ∧ (select q m).2.2 ∈ factors q := by
  have hq' : 0 < q := by omega
  obtain ⟨hc,hd⟩ := regular (show choices q m ≠ [] from fun h => he (mem_filter.mpr ⟨hm,h⟩))
  refine ⟨?_,hc,hd⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq' 2)
  calc
    _ ≤ denominator q m := Nat.mul_le_mul_left _ (by
      rw [pow_two]; exact Nat.mul_le_mul (mem_factors.mp hc).1 (mem_factors.mp hd).1)
    _ ≤ m*q + q := (block hq' m).2.le
    _ ≤ 4*q^3*q := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (mem_domain.mp hm).2.2
    _ = _ := by ring

end DSA.Small
