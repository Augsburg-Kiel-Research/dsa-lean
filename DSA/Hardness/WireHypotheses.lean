/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneralSource
public import DSA.Hardness.BitGeneralPower
public import DSA.Hardness.BitGeneralRates
import all DSA.Hardness.BitGeneralNear

@[expose] public section

/-!
# Width-three versions of the running-time assumptions

For 3-SAT, count the occurring variables and clauses. A width check
reduces this language to unrestricted SAT with linear size. The
polynomial in the bit length pays for the check and the original
binary variable names. No monotonicity of the time bound is assumed.
-/

namespace DSA.Hardness.Bit
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open TimeTransfer Filter Asymptotics

def threeSize (φ : CNF ℕ) := φ.numVars + φ.length

abbrev threeTime := Decides (KSAT 3) encCNF threeSize

private theorem guard_exists :
    ∃ (r : CNF ℕ → CNF ℕ) (C : ℕ), 0 < C ∧ ComputableInPolyTime r encCNF encCNF ∧
      (∀ φ, φ ∈ KSAT 3 ↔ r φ ∈ SAT) ∧
      ∀ φ, max 2 (nativeSize (r φ)) ≤ C * (threeSize φ + 1) := by
  obtain ⟨r,K,hr,mem,_,size⟩ := KSAT.exists_linear_size_reduction_toSAT 3
  refine ⟨r,K+2,by omega,hr,mem,fun φ => ?_⟩
  have cmp := size φ
  rw [Real.rpow_one] at cmp
  have nat : nativeSize (r φ) + 1 ≤ (K + 1)*(threeSize φ + 1) := by
    unfold nativeSize threeSize
    exact_mod_cast cmp
  rw [Nat.succ_mul]
  omega

private theorem decision_output {T : Time} {u : ℕ → ℝ}
    (h : Decides SAT encCNF nativeSize T) (ht : HasExponent T u) :
    ∃ f : CNF ℕ → Bool, Exp f encCNF encBool (u ∘ nativeSize) ∧
      ∀ φ, φ ∈ SAT ↔ f φ = true := by
  obtain ⟨c,t,s,hc,hm⟩ := h
  obtain ⟨f,hf,ok⟩ := decidableInTimeAndSpace_iff.mp hm
  obtain ⟨k,hk⟩ := ht
  refine ⟨f,⟨k,c,t,s,fun φ => (hc φ).trans ?_,hf⟩,ok⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (hk _ _) (Nat.cast_nonneg _)) le_rfl

/-- A single hard power for 3-SAT suffices at the very same power. -/
theorem weak_of_three (h : Weak threeTime) : Weak (Decides SAT encCNF nativeSize) := by
  obtain ⟨b,hb,hb',hard⟩ := h
  refine ⟨b,hb,hb',?_⟩
  rintro T dec ⟨u,hu,ht⟩
  obtain ⟨f,hf,ok⟩ := decision_output dec ht
  obtain ⟨r,C,hC,hr,mem,size⟩ := guard_exists
  have bound (φ : CNF ℕ) : (nativeSize (r φ))^1 ≤ C * (threeSize φ+1)^1 := by
    simpa only [pow_one] using (le_max_right _ _).trans (size φ)
  obtain ⟨T',dec',rate⟩ := power_transfer (μ := threeSize) (A := KSAT 3) (q := b)
    hr hf (ComputableInPolyTime.snd encCNF encBool)
    (fun φ => (mem φ).trans (ok _)) bound hC (by decide) hb.le (by simp) hu
  exact hard T' dec' rate

/-- The same logarithmic divisor is retained under the width check. -/
theorem log_of_three {a : ℝ} (ha : 0 ≤ a) (h : LogHard threeTime a) :
    LogHard (Decides SAT encCNF nativeSize) a := by
  rintro T dec ⟨u,hu,ht⟩
  obtain ⟨f,hf,ok⟩ := decision_output dec ht
  obtain ⟨r,C,hC,hr,mem,size⟩ := guard_exists
  have high : PeakBound (fun n => C * (n+1)) 0 := by
    refine ⟨(C:ℝ)*2,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    refine ⟨le_trans (by omega : 2 ≤ n+1) (Nat.le_mul_of_pos_left _ hC),?_⟩
    simp only [quasi,Real.rpow_zero,mul_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_assoc]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have rate : lifted 1 u =o[atTop] scaled (0+a) := by
    rw [zero_add]
    apply lifted_little (by decide)
    simp only [pow_one]
    have eq : (fun d : ℕ => (d : ℝ) / (lg d)^a) = scaled a := by ext; rfl
    rw [eq]
    exact hu
  obtain ⟨T',dec',time⟩ := peak_little (μ := threeSize) (A := KSAT 3) (a := a)
    hr (lifted_exp (by decide : 0 < 1) hf) (ComputableInPolyTime.snd encCNF encBool)
    (fun φ => (mem φ).trans (ok _))
    (fun φ => ⟨le_max_left _ _,by simpa only [pow_one] using size φ⟩)
    high (by simpa using ha) rate
  exact h T' dec' time

end DSA.Hardness.Bit
