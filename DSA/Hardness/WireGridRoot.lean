/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridDecision

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram

/-- The gap in terms of the largest height follows directly from
the height restriction, using 12 as an upper bound on √128. -/
theorem radical {K v : ℕ} (hK : 2 ≤ K) (bound : v*(Nat.clog 2 K)^2 ≤ 128*K)
    {c : ℝ} (hc : 0 < c) :
    (K:ℝ) + c/12*Real.sqrt ((K:ℝ)*v) ≤ (1+c/(Real.log K / Real.log 2))*K := by
  let L := Real.log K / Real.log 2
  have one : (1:ℝ) < K := by exact_mod_cast (show 1 < K from hK)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have pos : 0 < L := div_pos (Real.log_pos one) hl
  have lg : L ≤ (Nat.clog 2 K : ℝ) := by
    apply (div_le_iff₀ hl).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans one)
      (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) K)
  have le : (v:ℝ)*L^2 ≤ 144*K := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le lg 2) (Nat.cast_nonneg v)).trans
    exact_mod_cast bound.trans (Nat.mul_le_mul_right K (by decide : 128 ≤ 144))
  have h : Real.sqrt ((K:ℝ)*v)*L ≤ 12*K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg K)]
  rw [add_mul,one_mul]
  apply add_le_add_right
  change _ ≤ c/L*K
  rw [div_mul_eq_mul_div c L]
  apply (le_div_iff₀ pos).mpr
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

def RootHard (full : Bool) (c : ℝ) :=
  ∀ A : Set (List Job), (∀ x : Query, Family full x → ∀ h : Proper x.2.2,
    ((read x.2.2 h).Feasible x.2.1 → x.2.2 ∈ A) ∧
    ((∀ H, (read x.2.2 h).Feasible H →
      (x.2.1:ℝ)+c*Real.sqrt ((x.2.1:ℝ)*(palette x.2.2).sup id) ≤ H) → x.2.2 ∉ A)) →
    NPHard encStorage A

theorem root_hard : ∃ c : ℝ, 0 < c ∧ ∀ full, RootHard full c := by
  obtain ⟨γ,hγ,hard⟩ := np_hard
  refine ⟨γ/12,by positivity,?_⟩
  intro full A sep
  apply hard full A
  intro x fam h
  have low : 2 ≤ x.2.1 := by
    cases full
    · exact fam.1.1.low
    · exact fam.1.low
  have height : (palette x.2.2).sup id * (Nat.clog 2 x.2.1)^2 ≤ 128*x.2.1 := by
    by_cases nonempty : (palette x.2.2).Nonempty
    · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup _ nonempty id
      rw [eq]
      exact fam.2.2 i hi
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  obtain ⟨yes,no⟩ := sep x fam h
  exact ⟨yes,fun bad => no (fun H hf => (radical low height hγ).trans (bad H hf))⟩

end GridProgram
end DSA.Hardness.Wire
