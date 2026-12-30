/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireNearPCP
public import DSA.Hardness.WirePeakResults
public import DSA.Hardness.WireCommon
public import DSA.Hardness.WirePeakFilled
public import DSA.Hardness.WirePeakFour
public import DSA.Hardness.WireRoundDecision
import DSA.NearLinear.WrappedDeBruijnSATGap
import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Nearly linear SAT source for the sharp exponents

Each input clause of length k contributes max 1 (k − 2) clauses after
width-three splitting. This bounds the original clause and occurrence
count by four times the split clause count, including empty clauses.
The logarithmic exponent of the gap reduction is preserved.
-/

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity

private theorem clause_mass (φ : CNF ℕ) :
    φ.length + φ.vars.length ≤ 4 * inputSize φ := by
  apply le_trans _ (Nat.mul_le_mul_left 4 (show φ.to3CNF.length ≤ inputSize φ from
    le_max_right _ _))
  rw [CNF.length_to3CNF,CNF.length_vars]
  induction φ with
  | nil => simp
  | cons c φ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem Near.of_clause_mass {f : CNF ℕ → CNF ℕ} {C q : ℕ}
    (size : ∀ φ, (f φ).length ≤ C * (φ.length + φ.vars.length + 1) *
      ((φ.length + φ.vars.length).size + 1)^q) : Near f q := by
  refine ⟨C * 5 * 5^q,fun φ => ?_⟩
  have two : 2 ≤ inputSize φ := le_max_left _ _
  have bound := clause_mass φ
  have pos := Nat.clog_pos (by decide : 1 < 2) two
  have bits : (φ.length + φ.vars.length).size ≤ Nat.clog 2 (inputSize φ) + 3 := by
    apply Nat.size_le.mpr
    rw [pow_add,show (2 : ℕ)^3 = 8 by decide]
    have := Nat.le_pow_clog (by decide : 1 < 2) (inputSize φ)
    omega
  calc
    _ ≤ _ := size φ
    _ ≤ C * (5 * inputSize φ) * (5 * Nat.clog 2 (inputSize φ))^q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C (by omega)) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

/-- A single polynomial-time reduction supplies the gap and the nearly
linear bound, with the same fixed loss as the arithmetic reduction. -/
theorem near_arithmetic_source :
    ∃ f L q, GapMap f L (q+1) ClauseInput.beta ∧ Near f q := by
  obtain ⟨f,C,q,hf,hy,hn,hs⟩ := exists_nearLinear_clause_reduction_SAT_GapThreeSAT
  have near := Near.of_clause_mass hs
  obtain ⟨L,hl⟩ := near.polynomial
  rw [yes_GapThreeSAT] at hy
  refine ⟨f,L,q,⟨by norm_num [beta],by norm_num [beta],hf,fun φ h => hy h,?_,hl⟩,near⟩
  intro φ h
  have n := (mem_no_GapThreeSAT (by norm_num : (1:ℝ)-1/(3*2^77) < 1)).mp (hn h)
  refine ⟨n.1,?_⟩
  simpa only [beta,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,
    sub_sub_cancel] using n.2

theorem near_source : ∃ q, NearSource q := by
  obtain ⟨f,L,q,gap,near⟩ := near_arithmetic_source
  exact ⟨q,f,L,q+1,ClauseInput.beta,gap,near⟩

/-- The peak can be supplied. On the list alone the same distinctions
are NP-hard. The basic and filled images share their gap constant,
as do the three- and four-height images. -/
structure Decisions (q : ℕ) : Prop where
  basic : PeakProblem.Basic q
  filled : PeakProblem.Filled q
  shared : ∃ c : ℝ, 0 < c ∧ PeakProblem.BasicReduction c q ∧ PeakProblem.FilledReduction c q
  reduced : PeakProblem.Pair q
  four : PeakProblem.Four q

theorem decisions {q : ℕ} (h : NearSource q) : Decisions q :=
  ⟨PeakProblem.basic h, PeakProblem.filled h, PeakProblem.basic_and_filled h,
    PeakProblem.both h, PeakProblem.four h⟩

theorem sharp_of_sat : ∃ q, Sharp q ∧ Decisions q := by
  obtain ⟨q,h⟩ := near_source
  exact ⟨q,sharp h,decisions h⟩

/-- Both logarithmic grids, the five peak decision problems, every
fixed height cap and the supplied-packing reductions all use a single
SAT source. The coarser estimates remain available in Wire.main. -/
theorem lower_bounds :
    ∃ C G q : ℕ, Common C ∧
      (∀ full, Transfer.Conclusions (GridProgram.Separates full) G) ∧
      (∀ two contiguous, Transfer.Conclusions (Round.Decision two contiguous (Round.gamma beta)) C) ∧
      Sharp q ∧ Decisions q := by
  obtain ⟨f,L,q,gap,near⟩ := near_arithmetic_source
  obtain ⟨G,grid⟩ := GridProgram.enhanced_conclusions gap
  have src : NearSource q := ⟨f,L,q+1,beta,gap,near⟩
  exact ⟨_,G,q,common_of_gap gap,grid,fun two cont => Round.decision_conclusions two cont gap,
    sharp src,decisions src⟩

end DSA.Hardness.Wire
