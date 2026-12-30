/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAdviceProgram
public import DSA.Hardness.WireFillTransfer
public import DSA.Hardness.SourcePCP
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime


open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity

namespace Advice

variable {kind : Mode} {full : Bool} {v : CNF ℕ → List ℕ}
    {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ}

def call (full : Bool) (d : ℕ) (φ : CNF ℕ) : Query :=
  (d,ClauseInput.peak φ,jobs full φ)

def query (kind : Mode) (full : Bool) (v : CNF ℕ → List ℕ)
    (f : CNF ℕ → CNF ℕ) (C : ℕ) (φ : CNF ℕ) : Input :=
  (call full (C*Nat.clog 2 (inputSize φ)) (f φ),cutoff kind (count (f φ)),v (f φ))

theorem Program.poly (prog : Program kind full v) (hf : ComputableInPolyTime f encCNF encCNF)
    (C : ℕ) : ComputableInPolyTime (query kind full v f C) encCNF encoding := by
  have first : ComputableInPolyTime (fun φ => call full (C*Nat.clog 2 (inputSize φ)) (f φ))
      encCNF encQuery := by
    cases full
    · exact poly_reduce C hf
    · exact Fill.poly_reduce C hf
  have last : ComputableInPolyTime v encCNF (encList encNat) := by
    have t := mapWith (unary_to_binary.comp (snd encCNF encUnary)) id' prog.time
    change ComputableInPolyTime (fun x => (v x).map id) encCNF (encList encNat) at t
    simpa only [List.map_id] using t
  have hc := unary_to_binary.comp ((poly_cutoff kind).comp poly_count)
  have t := first.prod ((hc.prod last).comp hf)
  simp only [Function.comp_def] at t
  exact t

theorem call_valid (full : Bool) (φ : CNF ℕ) {d : ℕ}
    (hd : 0 < d) (hk : ClauseInput.peak φ ≤ 2^d) :
    if full then Fill.Valid (call full d φ) else Valid (call full d φ) := by
  cases full
  · exact (schedule_correct φ).valid (dimensions φ) hd hk
  · exact Fill.schedule_valid φ hd hk

theorem call_proper (full : Bool) (φ : CNF ℕ) : Proper (jobs full φ) := by
  cases full
  · exact (schedule_correct φ).proper
  · exact (Fill.schedule_correct φ).proper

theorem call_feasible (full : Bool) (φ : CNF ℕ) (H : ℝ) :
    (read _ (call_proper full φ)).Feasible H ↔ (ClauseInput.output φ).input.Feasible H := by
  cases full
  · exact (schedule_correct φ).feasible (call_proper false φ) H
  · exact Fill.feasible φ (call_proper true φ) H

theorem Program.correct (prog : Program kind full v) (h : GapMap f L p b)
    {A : Set Input} (sep : Separates kind full A) (φ : CNF ℕ) :
    φ.Satisfiable ↔ query kind full v f (multiplier L p b) φ ∈ A := by
  let z := query kind full v f (multiplier L p b) φ
  obtain ⟨bound,_,_,_,step⟩ := h.call φ
  have good : Correct kind full z :=
    ⟨call_proper full (f φ),step.positive,call_valid full (f φ) step.positive step.peak_bound,
      ⟨⟨count (f φ),(count_bounds _).1,rfl,rfl⟩,prog.valid (f φ)⟩⟩
  have g := h.gap φ
  constructor
  · intro yes
    obtain ⟨_,fit⟩ := g.accept yes
    exact (sep z good).1 ((call_feasible full (f φ) _).mpr ⟨_,fit⟩)
  · intro acc
    by_contra no
    have feas := (call_feasible full (f φ) _).mp ((sep z good).2 acc)
    obtain ⟨hc,large⟩ := multiplier_spec L p h.positive
    rw [min_eq_left (show (b : ℝ) ≤ 1/2 by simpa using (Rat.cast_le (K := ℝ)).mpr h.half)] at large
    have low := peak_low (f φ)
    have diff := (DSA.Hardness.separation (show 2 ≤ inputSize φ from le_max_left _ _)
      low bound.2 hc large).2
    exact (not_lt_of_ge (g.reject no _ feas)) (mul_lt_mul_of_pos_right (add_lt_add_right diff 1)
      (Nat.cast_pos.mpr (by omega : 0 < ClauseInput.peak (f φ)) : (0 : ℝ) < _))

abbrev Bounds (kind : Mode) (full : Bool) :=
  Parametric.Conclusions encoding accuracy (Separates kind full)

theorem Program.bounds (prog : Program kind full v) (h : GapMap f L p b) :
    Bounds kind full (multiplier L p b) :=
  Parametric.conclusions (d := accuracy) (D := Separates kind full)
    (Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1)
    (prog.poly h.time (multiplier L p b)) (fun _ => rfl) (fun sep φ => prog.correct h sep φ)

theorem split :
    ∃ C : ℕ, ∀ full : Bool, Bounds .short full C ∧ Bounds .logarithmic full C := by
  obtain ⟨_,L,p,h⟩ := arithmetic_source
  refine ⟨multiplier L p beta,fun full => ?_⟩
  obtain ⟨_,s⟩ := split_program (kind := .short) (by intro h; cases h) full
  obtain ⟨_,l⟩ := split_program (kind := .logarithmic) (by intro h; cases h) full
  exact ⟨s.bounds h,l.bounds h⟩

end Advice
end DSA.Hardness.Wire
