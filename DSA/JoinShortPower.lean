/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinShortCount

@[expose] public section

/-!
# Choosing the logarithmic height and the cube-root excess

The first height is two. On the other side the height is the least
integer s with 2ˢ ≥ n. Use the largest D with 2³⁴ D³ ≤ n as an
additive budget to disprove by counting.
-/

namespace DSA.Join.Short

def digits (n : ℕ) := (n-1).log2+1
def excess (n : ℕ) := Nat.findGreatest (fun D => 2^34 * D^3 ≤ n) (n+1)

theorem digits_spec {n : ℕ} (h : 2 ≤ n) :
    2^(digits n-1) < n ∧ n ≤ 2^digits n := by
  have hh := Nat.log2_self_le (show n-1 ≠ 0 by omega)
  have he : n-1 < 2^((n-1).log2+1) := Nat.lt_log2_self
  unfold digits
  rw [Nat.add_sub_cancel]
  omega

theorem cube (k : ℕ) (h : 128 ≤ k) : 2^34 * (k+1)^3 ≤ 2^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ (2:ℕ) (128+j)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have h₁ := Nat.zero_le (j^3)
    have h₂ := Nat.zero_le (j^2)
    linarith [Nat.zero_le j]

theorem excess_spec {n : ℕ} (hn : 2^128 < n) :
    2 ≤ digits n ∧ digits n ≤ excess n ∧ 2^34 * excess n ^ 3 ≤ n ∧
      n < 2^37 * excess n ^ 3 := by
  have h₀ : 128 ≤ (n-1).log2 := by
    by_contra! h
    have := (Nat.log2_lt (by omega : n-1 ≠ 0)).mp h
    omega
  have h₁ := cube _ h₀
  have h₂ := Nat.log2_self_le (by omega : n-1 ≠ 0)
  have h₃ : 2^34 * digits n ^ 3 ≤ n := h₁.trans (h₂.trans (Nat.sub_le n 1))
  have hl (x : ℕ) : x ≤ 2^34*x^3 := by
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) x).trans (Nat.le_mul_of_pos_left _ (by decide))
  have h₄ : digits n ≤ n+1 := ((hl _).trans h₃).trans (Nat.le_succ _)
  have he : digits n ≤ excess n := Nat.le_findGreatest (P := fun D => 2^34*D^3 ≤ n) h₄ h₃
  have he' : 2^34*excess n^3 ≤ n :=
    Nat.findGreatest_spec (P := fun D => 2^34*D^3 ≤ n) h₄ h₃
  have h₅ := (hl _).trans he'
  have ht : n < 2^34*(excess n+1)^3 := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := fun D => 2^34*D^3 ≤ n)
      (Nat.lt_succ_self (excess n)) (Nat.succ_le_succ h₅))
  have hd : 2 ≤ digits n := by unfold digits; omega
  refine ⟨hd,he,he',ht.trans_le ?_⟩
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show excess n+1 ≤ 2*excess n by omega) 3)).trans
  exact le_of_eq (by ring)

theorem some_order {n : ℕ} (hn : 2^128 < n) :
    ∃ σ : Equiv.Perm (Fin n),
      (↑(n+excess n:ℕ):ℝ) < opt (joined σ (show 0 < digits n from Nat.succ_pos _)) := by
  let s := digits n
  let D := excess n
  let A := 2*D
  let U := n/A+1
  obtain ⟨hs,hd,hc,_⟩ := excess_spec hn
  have hds : s ≤ D := hd
  have h₂ : 2 ≤ s := hs
  have hd' : 2 ≤ D := hs.trans hd
  have ha : 2 ≤ A := by unfold A; omega
  have hb : D^2 ≤ D^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : D ≤ D^3 := Nat.le_self_pow (by decide) _
  have h₃ : 2^34*D^3 ≤ n := hc
  have h₄ : A ≤ n := by unfold A; omega
  have h₅ : s*D ≤ n :=
    (Nat.mul_le_mul_right _ hds).trans (by rw [← pow_two]; omega)
  have hlo : n ≤ A*U := by
    have hm := Nat.mod_add_div n A
    have hv := Nat.mod_lt n (show 0 < A by omega)
    rw [show A*U = A*(n/A)+A by unfold U; ring]
    omega
  have hhi : A*U ≤ 2*n := by
    have hv := Nat.mul_div_le n A
    rw [show A*U = A*(n/A)+A by unfold U; ring]
    omega
  have h₆ : U ≤ 2^s := by
    have hm := Nat.mul_le_mul_right U ha
    exact le_trans (by omega : U ≤ n) (digits_spec (by omega : 2 ≤ n)).2
  by_contra! hp
  have hh := second_estimate (by omega : 0 < n) (show 1 ≤ U from Nat.succ_pos _) hlo hhi
    (show D+2 ≤ A by unfold A; omega) (show D+s ≤ A by unfold A; omega)
    (show 0 < s by omega) (by omega) h₆ h₅ hp
  have hx : n ≤ 2^33*D^3 := hh.trans_eq (by unfold A; ring)
  have h₇ : 0 < D^3 := by positivity
  omega

end DSA.Join.Short
