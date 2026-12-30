/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridTight
public import DSA.Hardness.WireGap
public import DSA.Hardness.SourcePCP

@[expose] public section

/-!
# Logarithmic peak gap for smaller requests

The reduction prints only binary jobs. The peak and accuracy in the
family restrictions witness properties of this list. The decision
procedure may answer arbitrarily inside the gap.
-/

namespace DSA.Hardness.Wire.GridProgram
open Triples GridPadding ClauseInput Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

def ListHard (full : Bool) (γ : ℝ) : Prop :=
  ∀ A : Set (List Job), (∀ x : Query, Family full x → ∀ h : Proper x.2.2,
    ((read x.2.2 h).Feasible x.2.1 → x.2.2 ∈ A) ∧
    ((∀ H, (read x.2.2 h).Feasible H →
      (1+γ/(Real.log x.2.1 / Real.log 2))*x.2.1 ≤ H) → x.2.2 ∉ A)) →
    NPHard encStorage A

variable {s : List Job} {H : Finset ℕ} {K N : ℕ} {γ : ℝ} {Y : Prop}

theorem PrintedGap.decision {ι : Type} [Fintype ι] {P : Prefix ι}
    (g : PrintedGap s H K γ Y) (dim : Dimensions P K N) (p : Prints (job P) s)
    (full : Bool) :
    Family full (Nat.clog 2 K,K,extend full K N s) ∧
      Wire.Gap γ Y (extend full K N s) K := by
  obtain ⟨hp,same⟩ := dim.same p full g.proper
  have valid := dim.valid p (Nat.clog_pos (by decide : 1 < 2) g.low)
    (Nat.le_pow_clog (by decide : 1 < 2) K) full
  refine ⟨valid,hp,?_,g.low,fun y => (same _).mpr (g.accept y),
    fun n T fit => g.reject n T ((same _).mp fit)⟩
  cases full
  · exact valid.1.1.peak
  · exact valid.1.peak

theorem decision_schedule (φ : CNF ℕ) {n : ℕ} (hn : 0 < n)
    (g : PrintedGap (largeSchedule n φ) H (largePeak (n*count φ)) γ Y)
    (full : Bool) :
    let k := largePeak (n*count φ)
    Family full (Nat.clog 2 k,k,enhanced full n φ) ∧
      Wire.Gap γ Y (enhanced full n φ) k :=
  g.decision (dimensions ((ClauseInput.source φ).replicate n)
    (Nat.mul_pos hn (count_bounds φ).1)) (largeSchedule_correct n φ hn) full

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

theorem list_reduction (h : GapMap f L p b) (full : Bool) :
    ∃ r : CNF ℕ → List Job, ComputableInPolyTime r encCNF encStorage ∧
      ∀ φ : CNF ℕ, ∃ k : ℕ, Family full (Nat.clog 2 k,k,r φ) ∧
        Wire.Gap (largeGain b) φ.Satisfiable (r φ) k :=
  ⟨_,(poly_binary_jobs (poly_enhanced full (copies b))).comp h.time,
    fun φ => ⟨_,decision_schedule (f φ) (copies_pos b) (large_print h φ) full⟩⟩

theorem list_hard (h : GapMap f L p b) (full : Bool) : ListHard full (largeGain b) := by
  obtain ⟨r,time,correct⟩ := list_reduction h full
  intro A sep
  refine CookLevin.SAT_npHard.trans ⟨r,time,?_⟩
  intro φ
  obtain ⟨_,family,gap⟩ := correct φ
  obtain ⟨yes,no⟩ := sep _ family gap.proper
  exact ⟨fun h => yes (gap.yes h),fun acc => by
    by_contra neg
    exact no (gap.no neg) acc⟩

theorem np_hard : ∃ γ : ℝ, 0 < γ ∧ ∀ full, ListHard full γ := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,(large_print h []).positive,list_hard h⟩

end DSA.Hardness.Wire.GridProgram
