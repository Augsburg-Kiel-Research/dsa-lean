/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireHypotheses
public import DSA.Hardness.VariableNorm
public import DSA.Hardness.WireBasicShape
public import DSA.Hardness.WireFillRates
public import DSA.Hardness.WireAdviceReduction

@[expose] public section

/-!
# Logarithmic hardness in the number of occurring variables

Normalize the width-three formula and discard repeated clauses before
amplifying the gap. This keeps the peak polynomial in the variable
count alone. The accuracy uses the number of variables in the original
formula, even if some disappear during normalization.
-/

namespace DSA.Hardness.Wire.Variables
open Triples ClauseInput Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open Filter Asymptotics
open TimeTransfer (denom parameter scaled LogHard)

abbrev sourceTime := Bit.Decides (KSAT 3) encCNF (fun φ => φ.numVars)

def size (φ : CNF ℕ) := max 2 φ.numVars

def constant (L p : ℕ) (b : ℚ) := multiplier (L * 9^p) (3*p) b

def query (full : Bool) (C : ℕ) (f : CNF ℕ → CNF ℕ) (φ : CNF ℕ) :=
  Advice.call full (denom C (size φ)) (f (vNorm φ))

def separates (full : Bool) := if full then Fill.Separates else BasicShape.Separates

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} {full : Bool} {A : Set Query}

theorem poly_query (hf : ComputableInPolyTime f encCNF encCNF) (full : Bool) (C : ℕ) :
    ComputableInPolyTime (query full C f) encCNF encQuery := by
  have v : ComputableInPolyTime size encCNF encUnary :=
    ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 2).prod poly_numVars)
  cases full
  · exact reduce_using (hf.comp poly_vNorm) (poly_accuracy C v) poly_count poly_peak poly_schedule
  · exact reduce_using (hf.comp poly_vNorm) (poly_accuracy C v) poly_count poly_peak Fill.poly_schedule

private theorem clause_bound (h : GapMap f L p b) (φ : CNF ℕ) :
    (f (vNorm φ)).length ≤ L * 9^p * (size φ + 1)^(3*p) := by
  have le : (vNorm φ).to3CNF.length ≤ 8*(size φ+1)^3 :=
    (le_max_right _ _).trans (vNorm_size φ)
  have one : 1 ≤ (size φ+1)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine (h.size _).trans ?_
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem separate {φ : CNF ℕ} {d : ℕ} (hd : 0 < d) (hk : peak φ ≤ 2^d)
    (sep : separates full A) :
    let x := Advice.call full d φ
    let P := read _ (Advice.call_proper full φ)
    (P.Feasible (peak φ) → x ∈ A) ∧ (x ∈ A → P.Feasible ((1+1/(d : ℝ))*peak φ)) := by
  cases full
  · exact sep _ ((schedule_correct φ).valid (dimensions _) hd hk) (shape_schedule φ)
  · exact sep _ (Fill.schedule_valid φ hd hk)

theorem correct (h : GapMap f L p b) (sep : separates full A) (φ : CNF ℕ) :
    φ ∈ KSAT 3 ↔ query full (constant L p b) f φ ∈ A := by
  let ψ := vNorm φ
  rw [vNorm_sat]
  have low := peak_low (f ψ)
  have hs : 2 ≤ size φ := le_max_left _ _
  obtain ⟨bound,_,_,_,step⟩ := ClauseInput.transfer hs (clause_bound h φ)
    h.positive (h.yes ψ) (h.no ψ)
  obtain ⟨yes,no⟩ := separate step.positive step.peak_bound sep
  have same := Advice.call_feasible full (f ψ)
  have g := h.gap ψ
  constructor
  · intro y
    obtain ⟨_,fit⟩ := g.accept y
    exact yes ((same _).mpr ⟨_,fit⟩)
  · intro acc
    by_contra neg
    have feas := (same _).mp (no acc)
    obtain ⟨hc,large⟩ := multiplier_spec (L*9^p) (3*p) h.positive
    rw [min_eq_left (show (b : ℝ) ≤ 1/2 by simpa using (Rat.cast_le (K := ℝ)).mpr h.half)] at large
    have diff := (DSA.Hardness.separation hs low bound.2 hc large).2
    exact (not_lt_of_ge (g.reject neg _ feas)) (mul_lt_mul_of_pos_right (add_lt_add_right diff 1)
      (Nat.cast_pos.mpr (by omega : 0 < ClauseInput.peak (f ψ)) : (0 : ℝ) < _))

/-- The two padded variable counts affect only a finite initial segment.
The hardness assumption itself uses the actual number of variables. -/
private theorem padded_rate {C : ℕ} (hC : 0 < C) {a : ℝ} (ha : 0 ≤ a)
    {u : ℕ → ℝ} (hu : u =o[atTop] parameter C a) :
    (fun v => u (denom C (max 2 v))) =o[atTop] scaled a := by
  have rate := (hu.comp_tendsto (TimeTransfer.tends hC)).trans_isBigO (TimeTransfer.log_est hC ha)
  apply rate.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2:ℕ)] with v hv
  rw [max_eq_right hv]
  rfl

theorem exclude (h : GapMap f L p b) {a : ℝ} (ha : 0 ≤ a)
    (hard : LogHard sourceTime a) {u : ℕ → ℝ}
    (hu : u =o[atTop] parameter (constant L p b) a) (full : Bool) :
    ¬ Transfer.Budget (separates full) u := by
  rintro ⟨α,out,solve,⟨test,ht,sep⟩,time⟩
  have pos : 0 < constant L p b :=
    Nat.zero_lt_of_lt (multiplier_spec (L*9^p) (3*p) h.positive).1
  obtain ⟨T,dec,small⟩ := Bit.little_transfer (μ := fun φ => φ.numVars) (A := KSAT 3)
    (poly_query h.time full (constant L p b)) time ht (fun φ => correct h sep φ)
    (fun _ => le_abs_self _) (padded_rate pos ha hu)
  exact hard T dec small

/-- One accuracy scale works for all logarithmic hypotheses in the
original number of variables and for both choices of load. -/
theorem logarithmic :
    ∃ C : ℕ, 0 < C ∧ ∀ {a : ℝ}, 0 ≤ a → LogHard sourceTime a →
      ∀ {u : ℕ → ℝ}, u =o[atTop] parameter C a →
        (¬ BasicShape.Budget u) ∧ (¬ Fill.Budget u) := by
  obtain ⟨_,L,p,h⟩ := arithmetic_source
  exact ⟨constant L p beta,Nat.zero_lt_of_lt (multiplier_spec (L*9^p) (3*p) h.positive).1,
    fun {_} ha hard {_} hu => ⟨exclude h ha hard hu false,exclude h ha hard hu true⟩⟩

end DSA.Hardness.Wire.Variables
