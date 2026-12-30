/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TimeTransferVariable

@[expose] public section

/-!
# Conditional running-time exclusions

The predicate sat specifies the admissible time functions of correct
SAT deciders in the chosen machine model. For the quasipolynomial
statement the corresponding predicate concerns a hard language.
The only reductions used here are the numerical running-time and
bit-length inequalities. Correctness and implementation on a particular
machine are separate obligations.
-/

namespace DSA.Hardness.TimeTransfer
open Filter Asymptotics

def SH (sat : Time → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ T, sat T → ¬ BigTime T (power (1-δ))

def Weak (sat : Time → Prop) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ T, sat T → ¬ BigTime T (power κ)

def LogHard (sat : Time → Prop) (a : ℝ) : Prop :=
  ∀ T, sat T → ¬ LittleTime T (scaled a)

def NoQP (decides : (ℕ → ℕ) → Prop) : Prop :=
  ∀ V, decides V → ¬ QP V

variable {sat : Time → Prop} {decides : (ℕ → ℕ) → Prop} {T U : Time}
  {V : ℕ → ℕ} {K : ℕ → ℕ} {C : ℕ} {δ p a : ℝ} {g : ℕ → ℝ}

theorem sublinear_cast {f : ℕ → ℕ} (h : SublinearExponent f) :
    (fun n => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := h m
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  have h₁ : 1 ≤ ε * (m:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hm).le
  have h₂ : (m:ℝ) * (f n : ℝ) ≤ n := by exact_mod_cast hN n hn
  have le := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (f n))
  rw [one_mul,mul_assoc] at le
  exact le.trans (mul_le_mul_of_nonneg_left h₂ hε.le)

theorem LogHard.sh (h : LogHard sat a) : SH sat := by
  rintro δ hδ _ T t ⟨e,he,ht⟩
  exact h T t ⟨e,he.trans_isLittleO (power_little_scaled a hδ),ht⟩

theorem SH.weak (h : SH sat) : Weak sat :=
  ⟨1-1/2,by norm_num,by norm_num,h (1/2) (by norm_num) (by norm_num)⟩

theorem SH.exclude (h : SH sat) (t : sat T) (call : OneCall (denom C) T U)
    (hC : 0 < C) (hδ : 0 < δ) (hd : δ < 1) : ¬ BigTime U (shRate C δ) :=
  fun time => h δ hδ hd T t (call.sh hC hd.le time)

theorem Weak.exclude (h : Weak sat) (t : sat T) (call : OneCall (denom C) T U)
    (hC : 0 < C) (hg : g =o[atTop] (fun n : ℕ => (n : ℝ))) :
    ¬ BigTime U (doubleRate g) := by
  obtain ⟨κ,hκ,_,hard⟩ := h
  exact fun time => hard T t (call.weak hC hκ hg time)

theorem SH.sublinear (h : SH sat) (t : sat T) (call : OneCall (denom C) T U)
    (hC : 0 < C) (hg : g =o[atTop] (fun n : ℕ => (n : ℝ))) :
    ¬ BigTime U (doubleRate g) :=
  h.weak.exclude t call hC hg

theorem NoQP.exclude (h : NoQP decides) (v : decides V) (reduce : ToSAT V T)
    (call : OneCall (denom C) T U) (hC : 0 < C) (hp : 1 ≤ p) :
    ¬ BigTime U (power p) :=
  fun time => h V v (qp_transfer reduce call hC hp time)

theorem LogHard.exclude (h : LogHard sat a) (t : sat T) (call : OneCall (denom C) T U)
    (hC : 0 < C) (ha : 0 ≤ a) : ¬ LittleTime U (parameter C a) :=
  fun time => h T t (call.logarithmic hC ha time)

theorem LogHard.superlog (h : LogHard sat a) (t : sat T) (call : OneCall (denom C) T U)
    (hC : 0 < C) (ha : 0 ≤ a)
    (hg : ∀ c : ℝ, ∀ᶠ d : ℕ in atTop, c*lg d ≤ g d) :
    ¬ BigTime U (doubleRate (fun d => (d : ℝ)/C - g d)) :=
  fun time => h T t (call.superlog hC ha hg time)

theorem SH.peak (h : SH sat) (t : sat T) (call : OneCall K T U)
    (bound : PeakBound K p) (hδ : 0 < δ) (hd : δ < 1) :
    ¬ BigTime U (power (1-δ)) :=
  fun time => h (δ/2) (by positivity) (by linarith) T t (call.peak_sh bound hδ hd.le time)

theorem LogHard.peak (h : LogHard sat a) (t : sat T) (call : OneCall K T U)
    (bound : PeakBound K p) (ha : 0 ≤ p+a) : ¬ LittleTime U (scaled (p+a)) :=
  fun time => h T t (call.peak_log bound ha time)

theorem SH.variable_peak (h : SH sat) (t : sat T) (call : PeakCall p T U)
    (hδ : 0 < δ) (hd : δ < 1) : ¬ BigTime U (power (1-δ)) :=
  fun time => h (δ/2) (by positivity) (by linarith) T t (call.sh hδ hd.le time)

theorem LogHard.variable_peak (h : LogHard sat a) (t : sat T) (call : PeakCall p T U)
    (ha : 0 ≤ p+a) : ¬ LittleTime U (scaled (p+a)) :=
  fun time => h T t (call.logarithmic ha time)

end DSA.Hardness.TimeTransfer
