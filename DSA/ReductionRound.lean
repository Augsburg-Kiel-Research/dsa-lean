/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Normalize
public import DSA.SweepTrials

/-!
# Integer rounding of nominal objects

Use the sweep precision D at accuracy ε/8. The finer ratio 1+1/D
and the unit h₀/D keep both roundings within the stated guarantees.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters

def grid (D : ℕ) (hd : 1024 ≤ D) : Rounding.Grid where
  l := tiny D
  m := D
  bits := bits D
  pos := tiny_pos hd
  steps := by omega

def integerBound (D : ℕ) := 2 * D * tinyDen D (base D)

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {ε : ℚ}

theorem precision_large (hε : 0 < ε) : 1024 ≤ Sweep.D (ε/8) :=
  Nat.le_mul_of_pos_right _ (Rounding.accuracy_pos (by positivity : 0 < ε/8))

theorem reach_two (hd : 1024 ≤ D) : 2 ≤ tiny D * 2 ^ bits D := by
  have hn := precision_pos D (lt_of_lt_of_le (by omega) (base_large hd))
  have hp : (0 : ℚ) < tinyDen D (base D) := by unfold tinyDen; positivity
  rw [tiny,one_div,inv_mul_eq_div,le_div_iff₀ hp]
  suffices hh : 2 * tinyDen D (base D) ≤ 2 ^ bits D by exact_mod_cast hh
  calc
    _ ≤ 2 * ((D^38)^(104*D))^40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((precision_le hd (base_large hd)).trans (Nat.pow_le_pow_left (base_le hd) _)) _)
    _ = 2 * D^(158080*D) := by rw [← pow_mul,← pow_mul]; congr 2; omega
    _ ≤ 2 * (2^(D.log2+1))^(158080*D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_succ',mul_comm (D.log2+1)]
      have := Nat.mul_le_mul_right (D.log2+1) (show 158080*D+1 ≤ 160000*D by omega)
      rw [add_mul,one_mul] at this
      exact Nat.pow_le_pow_right (by decide) (by unfold bits; omega)

theorem tau_upper (hd : 1024 ≤ D) : tau D ≤ 1 / 1024 := by
  have hp : (1024 : ℚ) ≤ D := by exact_mod_cast hd
  have ht := (tau_le hd).trans (error_le hd)
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1024) hp]

theorem covers (hd : 1024 ≤ D) (hl : ∀ i, tiny D ≤ X.height i)
    (hp : X.peak ≤ 1 + 6 * tau D) : (grid D hd).Covers X :=
  ⟨hl, hp.trans (le_trans (by linarith [tau_upper hd] : 1 + 6 * tau D ≤ 2) (reach_two hd))⟩

theorem unit_bound (hd : 1024 ≤ D) :
    (grid D hd).unit * (integerBound D : ℚ) = 2 := by
  have hn := precision_pos D (lt_of_lt_of_le (by omega) (base_large hd))
  have hp : (0 : ℚ) < tinyDen D (base D) := by unfold tinyDen; positivity
  have hh : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by omega)
  simp only [grid,Rounding.Grid.unit,tiny,integerBound,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem peak_bound (hd : 1024 ≤ D) (hl : ∀ i, tiny D ≤ X.height i)
    (hp : X.peak ≤ 1 + 6 * tau D) :
    ⌈((grid D hd).rounded X).peak⌉₊ ≤ integerBound D := by
  rw [Nat.ceil_le,← mul_le_mul_iff_right₀ (grid D hd).unit_pos,unit_bound]
  apply (covers hd hl hp).peak_transfer.trans
  have hd' : (1024 : ℚ) ≤ D := by exact_mod_cast hd
  have hv : Rounding.loss (grid D hd).m ≤ 1 + 2 / (1024 : ℚ) :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd')
  exact (mul_le_mul hv (hp.trans (by linarith [tau_upper hd] :
    1 + 6 * tau D ≤ 1 + 6 / 1024)) X.peak_nonneg (by norm_num)).trans (by norm_num)

theorem class_bound (hd : 1024 ≤ D) (X : Instance ι) :
    (Finset.univ.image ((grid D hd).rounded X).height).card ≤ classes D + 1 :=
  (grid D hd).class_bound X

theorem ratio_bound (hε : 0 < ε) :
    (1 + tau (Sweep.D (ε/8))) * Rounding.loss (Sweep.D (ε/8)) * (1 + ε/8) ≤ 1 + ε := by
  let d := Sweep.D (ε/8)
  let a := Sweep.theta (ε/8)
  have hd := precision_large hε
  have hp : 0 ≤ a := by unfold a Sweep.theta; positivity
  have h₁ : a ≤ 1 / 1024 := (Sweep.theta_le (by positivity : 0 < ε/8)).1
  have h₂ : 150*a ≤ ε/8 := (Sweep.theta_le (by positivity : 0 < ε/8)).2
  have ht : tau d ≤ a := by
    have hh : 2 * tau d ≤ a := (tau_le hd).trans (error_le hd)
    linarith
  have he : Rounding.loss d = 1 + 2*a := by unfold Rounding.loss a Sweep.theta d; ring
  change (1 + tau d) * Rounding.loss d * (1 + ε/8) ≤ _
  rw [he]
  have hb : (1 + tau d) * (1 + 2*a) ≤ 1 + 4*a := by
    apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (by positivity : 0 ≤ 1+2*a)).trans
    nlinarith
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1 + ε/8)).trans
  nlinarith [mul_le_mul_of_nonneg_right h₁ hε.le]

end DSA.Reduction
