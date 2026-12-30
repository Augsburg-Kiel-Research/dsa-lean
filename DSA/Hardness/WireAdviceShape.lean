/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGap
public import DSA.Hardness.WireAdviceHalves

@[expose] public section

/-!
# Supplied packings on the restricted basic family

The advice is combined with the shape restrictions of the original
instance. For constant load the original list is an initial segment
and only the prescribed unit jobs have been appended. This is a
promise on the input and does not require a separate witness.
-/

namespace DSA.Hardness.Wire.Advice.Shaped
open Triples ClauseInput Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

def origin (kind : Mode) (full : Bool) (z : Input) : Prop :=
  if full then
    ∃ (M : ℕ) (s : List Job), 0 < M ∧ z.1.2.1 = Basic.peak M ∧ z.2.1 = cutoff kind M ∧
      Valid (z.1.1,z.1.2.1,s) ∧ Shape s z.1.2.1 ∧
      z.1.2.2 = Wire.fill z.1.2.1 (Fill.slots M) s ∧
      s.length ≤ z.1.2.2.length ∧
      z.1.2.2.length ≤ s.length + Basic.rows M * (56*Basic.bits M*Basic.rows M+16)
  else Shape z.1.2.2 z.1.2.1

structure Correct (kind : Mode) (full : Bool) (z : Input) : Prop extends
    Advice.Correct kind full z where
  shape : origin kind full z

def Separates (kind : Mode) (full : Bool) (A : Set Input) : Prop :=
  ∀ z, ∀ h : Correct kind full z,
    ((read z.1.2.2 h.proper).Feasible z.1.2.1 → z ∈ A) ∧
    (z ∈ A → (read z.1.2.2 h.proper).Feasible ((1+1/(accuracy z : ℝ))*z.1.2.1))

abbrev Bounds (kind : Mode) (full : Bool) :=
  Parametric.Conclusions encoding accuracy (Separates kind full)

variable {kind : Mode} {full : Bool} {v : CNF ℕ → List ℕ}
    {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

theorem correct (prog : Program kind full v) (h : GapMap f L p b) (φ : CNF ℕ) :
    Correct kind full (query kind full v f (multiplier L p b) φ) := by
  obtain ⟨_,_,_,_,step⟩ := h.call φ
  refine ⟨⟨call_proper full (f φ),step.positive,call_valid full (f φ) step.positive step.peak_bound,
    ⟨⟨count (f φ),(count_bounds _).1,rfl,rfl⟩,prog.valid (f φ)⟩⟩,?_⟩
  cases full
  · exact shape_schedule (f φ)
  · exact ⟨count (f φ),schedule (f φ),(count_bounds _).1,rfl,rfl,
      (schedule_correct _).valid (dimensions _) step.positive step.peak_bound,
      shape_schedule _,rfl,Fill.length_bounds _⟩

theorem realizes (prog : Program kind full v) (h : GapMap f L p b) (φ : CNF ℕ) :
    let z := query kind full v f (multiplier L p b) φ
    Correct kind full z ∧ Gap (coefficient b) φ.Satisfiable z.1.2.2 z.1.2.1 := by
  intro z
  have good := correct prog h φ
  have eq := call_feasible full (f φ)
  have g := h.gap φ
  refine ⟨good,good.proper,?_,peak_low _,?_,?_⟩
  · have dom : if full then Fill.Valid z.1 else Valid z.1 := good.domain
    split at dom <;> exact dom.peak
  · intro yes
    obtain ⟨_,fit⟩ := g.accept yes
    exact (eq _).mpr ⟨_,fit⟩
  · intro no H fit
    exact g.reject no H ((eq _).mp fit)

theorem reduction (prog : Program kind full v) (h : GapMap f L p b)
    {A : Set Input} (sep : Separates kind full A) (φ : CNF ℕ) :
    φ.Satisfiable ↔ query kind full v f (multiplier L p b) φ ∈ A := by
  obtain ⟨good,gap⟩ := realizes prog h φ
  obtain ⟨yes,no⟩ := sep _ good
  refine ⟨fun y => yes (gap.yes y),fun acc => ?_⟩
  by_contra neg
  obtain ⟨hc,large⟩ := multiplier_spec L p h.positive
  rw [min_eq_left (show (b : ℝ) ≤ 1/2 by simpa using (Rat.cast_le (K := ℝ)).mpr h.half)] at large
  have low := peak_low (f φ)
  have diff := (DSA.Hardness.separation (show 2 ≤ inputSize φ from le_max_left _ _)
    low (h.call φ).1.2 hc large).2
  exact (not_lt_of_ge (gap.no neg _ (no acc))) (mul_lt_mul_of_pos_right (add_lt_add_right diff 1)
    (Nat.cast_pos.mpr (by omega : 0 < ClauseInput.peak (f φ)) : (0 : ℝ) < _))

theorem of_gap (h : GapMap f L p b) (kind : Mode) (full : Bool) :
    Bounds kind full (multiplier L p b) := by
  obtain ⟨_,prog⟩ := program kind full
  exact Parametric.conclusions (d := accuracy) (D := Separates kind full)
    (Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1)
    (prog.poly h.time (multiplier L p b)) (fun _ => rfl) (fun sep φ => reduction prog h sep φ)

theorem all_modes : ∃ C : ℕ, ∀ kind full, Bounds kind full C := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,of_gap h⟩

/-- The gap problem needs just the list, cutoff and supplied addresses. -/
abbrev Raw := List Job × ℕ × List ℕ
abbrev rawEncoding := encProd encStorage extra

def raw (z : Input) : Raw := (z.1.2.2,z.2)

theorem poly_raw : ComputableInPolyTime raw encoding rawEncoding := by
  open ComputableInPolyTime in
    exact (fst encQuery extra).snd'.snd'.prod (snd encQuery extra)

def ListHard (kind : Mode) (full : Bool) (c : ℝ) : Prop :=
  ∀ A : Set Raw, (∀ z : Input, ∀ hx : Correct kind full z,
    ((read z.1.2.2 hx.proper).Feasible z.1.2.1 → raw z ∈ A) ∧
    ((∀ H, (read z.1.2.2 hx.proper).Feasible H →
      (1+c/(Real.log z.1.2.1 / Real.log 2))*z.1.2.1 ≤ H) → raw z ∉ A)) →
    NPHard rawEncoding A

theorem list_hard (h : GapMap f L p b) (kind : Mode) (full : Bool) :
    ListHard kind full (coefficient b) := by
  obtain ⟨_,prog⟩ := program kind full
  intro A sep
  refine CookLevin.SAT_npHard.trans ⟨_,poly_raw.comp (prog.poly h.time (multiplier L p b)),?_⟩
  intro φ
  obtain ⟨good,gap⟩ := realizes prog h φ
  obtain ⟨yes,no⟩ := sep _ good
  exact ⟨fun y => yes (gap.yes y),fun acc => by
    by_contra neg
    exact no (gap.no neg) acc⟩

/-- All six families have the same positive gap even when decisions
strictly between its endpoints are unrestricted. -/
theorem np_hard : ∃ c : ℝ, 0 < c ∧ ∀ kind full, ListHard kind full c := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,coefficient_pos (Rat.cast_pos.mpr h.positive),list_hard h⟩

theorem tests_value {v : Input → Ratio}
    (good : ∀ x : Input, ∀ hx : Correct kind full x, 0 < (v x).2 ∧
      ValueEstimate (read x.1.2.2 hx.proper) (1+1/(accuracy x : ℝ)) (value (v x))) :
    Parametric.TestsFor encoding (Separates kind full) encRatio v := by
  refine ⟨_,lift_test poly_valueTest,?_⟩
  intro x hx
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := good x hx
  have eq : valueTest x.1 (v x) = true ↔ value (v x) ≤ (1+1/(accuracy x : ℝ))*x.1.2.1 :=
    checkValue_iff hx.positive _ _ pos
  exact ⟨fun h => eq.mpr (bound _ h),fun h => ⟨y,fit.mono (eq.mp h)⟩⟩

theorem tests_placement {y : Input → List Ratio}
    (good : ∀ x : Input, ∀ hx : Correct kind full x, (∀ v ∈ y x, 0 < v.2) ∧
      ∃ H, (read x.1.2.2 hx.proper).Approx (1+1/(accuracy x : ℝ)) (placement x.1.2.2 (y x)) H) :
    Parametric.TestsFor encoding (Separates kind full) encPlacement y := by
  refine ⟨_,lift_test poly_placementTest,?_⟩
  intro x hx
  obtain ⟨pos,H,fit,bound⟩ := good x hx
  have eq : placementTest x.1 (y x) = true ↔ ∀ i, placement x.1.2.2 (y x) i +
      (read x.1.2.2 hx.proper).height i ≤ (1+1/(accuracy x : ℝ))*x.1.2.1 := by
    simpa only [placementTest,read,accuracy,Rat.cast_natCast] using
      checkPlacement_iff hx.positive x.1.2.1 x.1.2.2 (y x) pos
  constructor
  · intro h
    exact eq.mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.1.2.2 (y x),?_,fit.bottom,eq.mp h,fit.sep⟩
    positivity

end DSA.Hardness.Wire.Advice.Shaped
