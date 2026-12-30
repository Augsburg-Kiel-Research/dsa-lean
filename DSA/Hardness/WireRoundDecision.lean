/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireCall

public import DSA.Hardness.WireGap
public import DSA.Hardness.WireRoundsTransfer
public import DSA.Hardness.SourcePCP

@[expose] public section

/-!
# Exact decision promises for Round-SAP and Round-UFP

The two branches use capacities 24 and 14. Their respective denominators
are 250 and 442 times the ceiling of the binary logarithm of the number
of copies. Answers strictly between the two promise cases are unrestricted.
The polynomial reduction to a binary list of requests omits both the
number of copies and the accuracy parameter.
-/

namespace DSA.Hardness.Wire.Round
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

noncomputable def gamma (b : ℚ) : ℝ := fraction (adjusted b) 21 incidence

theorem gamma_pos {b : ℚ} (h : 0 < b) : 0 < gamma b :=
  fraction_pos (ClauseInput.positive (Rat.cast_pos.mpr h)) (by decide : 0 < 21) incidence

noncomputable def threshold (two : Bool) (γ : ℝ) (m : ℕ) : ℝ :=
  (1 + γ / (factor two * Nat.clog 2 m)) * m

/-- Feasible copy counts. The contiguous case is Round-SAP. -/
def counts {s : List Job} (two contiguous : Bool) (hs : Proper s) : Set ℕ :=
  {N | if contiguous then (path s hs).RoundSAP N (capacity two)
    else (path s hs).RoundUFP N (capacity two)}

/-- A decision may be arbitrary when the optimum lies inside the gap. -/
def Distinguishes (two contiguous : Bool) (γ : ℝ) {s : List Job} (hs : Proper s)
    (m : ℕ) (accept : Prop) : Prop :=
  (IsLeast (counts two contiguous hs) m → accept) ∧
  ((∀ N ∈ counts two contiguous hs, threshold two γ m ≤ (N : ℝ)) → ¬ accept)

def RawDecision (two contiguous : Bool) (γ : ℝ) (A : Set (List Job)) : Prop :=
  ∀ s m, ∀ hs : Proper s, 2 ≤ m → (read s hs).peak = ((m * capacity two : ℕ) : ℚ) →
    palette s ⊆ allowed two → Distinguishes two contiguous γ hs m (s ∈ A)

/-- The same decision promise with an additional clock for running-time statements. -/
def Decision (two contiguous : Bool) (γ : ℝ) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ h : Valid two x, Distinguishes two contiguous γ h.proper x.2.1 (x ∈ A)

structure RawGap (two : Bool) (γ : ℝ) (Y : Prop) (s : List Job) (m : ℕ) : Prop where
  proper : Proper s
  low : 2 ≤ m
  peak : (read s proper).peak = ((m * capacity two : ℕ) : ℚ)
  demands : palette s ⊆ allowed two
  lower : ∀ N, (path s proper).RoundUFP N (capacity two) → m ≤ N
  yes : Y → (path s proper).RoundSAP m (capacity two)
  no : ¬Y → ∀ N, (path s proper).RoundUFP N (capacity two) → threshold two γ m ≤ (N : ℝ)

namespace RawGap

variable {two contiguous : Bool} {γ : ℝ} {Y : Prop} {s : List Job} {m : ℕ}

theorem correct (g : RawGap two γ Y s m) {accept : Prop}
    (h : Distinguishes two contiguous γ g.proper m accept) : Y ↔ accept := by
  have relax {N : ℕ} (a : N ∈ counts two contiguous g.proper) :
      (path s g.proper).RoundUFP N (capacity two) := by
    cases contiguous
    · exact a
    · exact Prefix.RoundSAP.ufp a
  constructor
  · intro y
    refine h.1 ⟨?_,fun _ a => g.lower _ (relax a)⟩
    cases contiguous
    · exact (g.yes y).ufp
    · exact g.yes y
  · intro a
    by_contra no
    exact h.2 (fun _ z => g.no no _ (relax z)) a

private theorem from_jobs {I : Type} [Fintype I] {P : Prefix I}
    (h : Prints (job P) s) (low : 2 ≤ m)
    (pk : P.input.peak = ((m * capacity two : ℕ) : ℚ))
    (demands : ∀ i, P.height i ∈ allowed two)
    (lower : ∀ N, P.RoundUFP N (capacity two) → m ≤ N)
    (yes : Y → P.RoundSAP m (capacity two))
    (no : ¬Y → ∀ N, P.RoundUFP N (capacity two) → threshold two γ m ≤ (N : ℝ)) :
    RawGap two γ Y s m := by
  refine ⟨h.proper,low,(h.peak h.proper).trans pk,?_,fun _ a => lower _ (ufp h h.proper a),
    fun y => sap h h.proper (yes y),fun n _ a => no n _ (ufp h h.proper a)⟩
  rw [h.palette]
  intro j hj
  obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hj
  exact demands i

theorem of_formula (two : Bool) {M V b : ℕ} {F : Formula M V} {β : ℝ} {t : FormulaTable}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (p : Represents t F) :
    RawGap two (fraction β 21 b) Y ((if two then program14 else program24) M t) (21*M) := by
  have low : 2 ≤ 21*M := by omega
  cases two
  · have pk : (Rounds.output F hM).input.peak = (((21*M)*24 : ℕ) : ℚ) :=
      Tests.program_peak (canonical_lists 0 F) (Rounds.bits M) (by omega) (by decide : 6 ≤ 6)
    exact from_jobs (two := false) (printed24 p hM) low pk (Rounds.demands F hM)
      (fun _ a => Rounds.lower hM a)
      (fun y => (hy y).elim fun _ ha => Rounds.yes hM ha)
      (fun n _ a => Rounds.gap hM hb hβ (hn n) a)
  · exact from_jobs (two := true) (printed14 p hM) low (TwoRounds.peak F hM)
      (TwoRounds.demands F hM) (fun _ a => TwoRounds.lower hM a)
      (fun y => (hy y).elim fun _ ha => TwoRounds.yes hM ha)
      (fun n _ a => TwoRounds.gap hM hb hβ (hn n) a)

end RawGap

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

theorem raw_gap (two : Bool) (h : GapMap f L p b) (φ : CNF ℕ) :
    RawGap two (gamma b) φ.Satisfiable (schedule two (f φ)) (21*count (f φ)) := by
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have rat : (b : ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h.half
  have v := bridge (Expansion.graph (formula (f φ))) rat (h.yes φ) (h.no φ)
  exact RawGap.of_formula two (count_bounds (f φ)).1 (occurrence (f φ)) hp
    v.2.2.2.1 v.2.2.2.2 ⟨sourceTable_length _,sourceTable_eq _⟩

theorem raw_time (two : Bool) (h : GapMap f L p b) :
    ComputableInPolyTime (fun φ => schedule two (f φ)) encCNF encStorage :=
  (poly_binary_jobs (poly_schedule two)).comp h.time

theorem raw_hard (h : GapMap f L p b) {two contiguous : Bool}
    {A : Set (List Job)} (sep : RawDecision two contiguous (gamma b) A) :
    NPHard encStorage A := by
  refine CookLevin.SAT_npHard.trans ⟨_,raw_time two h,fun φ => ?_⟩
  have g := raw_gap two h φ
  exact g.correct (sep _ _ g.proper g.low g.peak g.demands)

/-- One explicit positive numerator works for both capacities and either path problem. -/
theorem np_hard :
    0 < gamma beta ∧ ∀ two contiguous : Bool, ∀ A : Set (List Job),
      RawDecision two contiguous (gamma beta) A → NPHard encStorage A := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨gamma_pos h.positive,fun _ _ _ a => raw_hard h a⟩

theorem decision_call (two contiguous : Bool) (h : GapMap f L p b) :
    Transfer.Call (Decision two contiguous (gamma b)) (multiplier L p b) := by
  refine ⟨Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1,_,
    (poly_reduce two (multiplier L p b) h.time),fun _ => rfl,?_⟩
  intro A sep φ
  have g := raw_gap two h φ
  obtain ⟨hd,bound,_⟩ := margin two h φ
  have hx : Valid two (reduce two f (multiplier L p b) φ) :=
    ⟨g.proper,hd,g.low,bound,g.peak,g.demands⟩
  exact g.correct (sep _ hx)

theorem decision_conclusions (two contiguous : Bool) (h : GapMap f L p b) :
    Transfer.Conclusions (Decision two contiguous (gamma b)) (multiplier L p b) := by
  exact (decision_call two contiguous h).deterministic

theorem decision_main :
    ∃ C : ℕ, ∀ two contiguous : Bool,
      Transfer.Conclusions (Decision two contiguous (gamma beta)) C := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,fun two contiguous => decision_conclusions two contiguous h⟩

end DSA.Hardness.Wire.Round
