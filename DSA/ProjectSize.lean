/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectParams

@[expose] public section

namespace DSA.Project.Code

/-! The exponent of the padding is bounded by a fixed power of 2qd,
with the power multiplied by q only after the two q-th powers in N.
These closure lemmas keep that dependence explicit. -/

def d (p : Params) := ⌈1/p.ε⌉₊
def base (p : Params) := 2*p.q*d p

theorem dp (p : Params) : 0 < d p := Nat.ceil_pos.mpr (div_pos zero_lt_one p.he)
theorem q_base (p : Params) : 2*p.q ≤ base p := Nat.le_mul_of_pos_right _ (dp p)
theorem two_base (p : Params) : 2 ≤ base p := (Nat.le_mul_of_pos_right _ p.hq).trans (q_base p)
theorem base_two (p : Params) : 2 ≤ (base p:ℚ) := by exact_mod_cast two_base p
theorem base_one (p : Params) : 1 ≤ (base p:ℚ) := by linarith [base_two p]

def degree (wide : Bool) (p : Params) := if wide then p.q else 1

theorem degree_pos (t : Bool) (p : Params) : 0 < degree t p := by
  cases t
  · exact Nat.one_pos
  exact p.hq

def Bound (wide : Bool) (f : Params → ℚ) : Prop :=
  ∃ A : ℕ, ∀ p : Params, 0 ≤ f p ∧ f p ≤ (base p : ℚ)^(A*degree wide p)

namespace Bound
variable {t : Bool} {f g : Params → ℚ}

theorem mono (hf : Bound t f) (h : ∀ p, 0 ≤ g p ∧ g p ≤ f p) : Bound t g := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A,fun p => ⟨(h p).1,(h p).2.trans (hA p).2⟩⟩

theorem cong (hf : Bound t f) (h : ∀ p, f p = g p) : Bound t g := funext h ▸ hf

theorem constant (n : ℕ) : Bound t (fun _ => (n:ℚ)) := by
  refine ⟨n,fun p => ⟨Nat.cast_nonneg _,?_⟩⟩
  have hh : n ≤ base p ^ (n*degree t p) := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (two_base p) _).trans
      (Nat.pow_le_pow_right (by have := two_base p; omega) (Nat.le_mul_of_pos_right _ (degree_pos _ _))))
  dsimp only
  exact_mod_cast hh

theorem mul (hf : Bound t f) (hg : Bound t g) : Bound t (fun p => f p*g p) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,fun p => ⟨mul_nonneg (hA p).1 (hB p).1,?_⟩⟩
  rw [add_mul,pow_add]
  exact mul_le_mul (hA p).2 (hB p).2 (hB p).1 (by positivity)

theorem add (hf : Bound t f) (hg : Bound t g) : Bound t (fun p => f p+g p) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B+1,fun p => ⟨add_nonneg (hA p).1 (hB p).1,?_⟩⟩
  have hs := base_one p
  have h1 := (hA p).2.trans (pow_le_pow_right₀ hs
    (Nat.mul_le_mul_right _ (Nat.le_add_right A B)))
  have h2 := (hB p).2.trans (pow_le_pow_right₀ hs
    (Nat.mul_le_mul_right _ (Nat.le_add_left B A)))
  rw [add_mul,one_mul,pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((base_two p).trans (le_self_pow₀ hs (degree_pos t p).ne')) (by positivity))
  linarith

theorem pow (hf : Bound t f) (n : ℕ) : Bound t (fun p => (f p)^n) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨A*n,fun p => ⟨pow_nonneg (hA p).1 _,?_⟩⟩
  rw [mul_right_comm A n,pow_mul]
  exact pow_le_pow_left₀ (hA p).1 (hA p).2 n

theorem ceil (hf : Bound t f) : Bound t (fun p => (⌈f p⌉₊:ℚ)) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨A,fun p => ⟨Nat.cast_nonneg _,?_⟩⟩
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr (Nat.ceil_le.mpr (by rw [Nat.cast_pow]; exact (hA p).2))

theorem lift (hf : Bound false f) : Bound true f := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨A,fun p => ⟨(hA p).1,(hA p).2.trans ?_⟩⟩
  exact pow_le_pow_right₀ (base_one p) (Nat.mul_le_mul_left A p.hq)

theorem qpow (hf : Bound false f) : Bound true (fun p => f p ^ p.q) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨A,fun p => ⟨pow_nonneg (hA p).1 _,?_⟩⟩
  have h := pow_le_pow_left₀ (hA p).1 (hA p).2 p.q
  simpa only [degree,ite_true,Bool.false_eq_true,ite_false,mul_one,pow_mul] using h

theorem q : Bound false (fun p => (p.q:ℚ)) := by
  refine ⟨1,fun p => ⟨Nat.cast_nonneg _,?_⟩⟩
  simp only [degree,Bool.false_eq_true,ite_false,mul_one,pow_one]
  exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (q_base p))

theorem inv_eps : Bound false (fun p => 1/p.ε) := by
  refine ⟨1,fun p => ⟨(div_pos zero_lt_one p.he).le,?_⟩⟩
  simp only [degree,Bool.false_eq_true,ite_false,mul_one,pow_one]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by decide) p.hq)))

theorem one : Bound t (fun _ => 1) := by simpa using constant (t := t) 1
theorem two : Bound t (fun _ => 2) := by simpa using constant (t := t) 2
theorem four : Bound t (fun _ => 4) := by simpa using constant (t := t) 4

end Bound

end DSA.Project.Code
