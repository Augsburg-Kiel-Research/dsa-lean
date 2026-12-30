/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAssemble
public import DSA.Hardness.FrontTimeProgram
public import DSA.Hardness.OccurrenceTimeSource
public import DSA.Hardness.WireEncoding
public import DSA.Hardness.SourceSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

open Cslib.Complexity Cslib.Logic.PL Triples Triples.Basic
open Triples.ClauseInput (source count sourceTable)

def schedule (φ : CNF ℕ) := assemble (count φ) (sourceTable φ)

theorem schedule_correct (φ : CNF ℕ) :
    Prints (job (ClauseInput.output φ)) (schedule φ) :=
  assemble_correct (F := source φ)
    ⟨ClauseInput.sourceTable_length φ,ClauseInput.sourceTable_eq φ⟩
      (ClauseInput.count_bounds φ).1

@[fun_prop]
theorem poly_steps : ComputableInPolyTime steps encUnary encUnary := by
  polytime [steps]

theorem poly_events_of {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}
    (hc : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) :
    ComputableInPolyTime
      (fun z : α × ℕ × ℕ => events (M z.1) (u z.1) z.2.1 z.2.2)
      (encProd e Code.encPair) encLine := by
  simp only [events]
  have hL := poly_bits.comp hc
  have he := poly_extra.comp hc
  have hq := unary_add' (unary_mul' (const 6) hc) he
  have hf (g : ℕ) : ComputableInPolyTime
      (fun z : α × ℕ => reports (extra (M z.1)) (u z.1) g z.2)
      (encProd e encUnary) Code.encPair :=
    poly_reports_of (he.comp (fst e encUnary)) (hu.comp (fst e encUnary))
      (const g) (snd e encUnary)
  have t := Code.poly_plan (f := fun z => reports (extra (M z)) (u z))
    hL (poly_rows.comp hc) hq (unary_mul' (const 210) hL) hf
  simp only [Function.comp_def] at t
  exact t

theorem poly_assemble_of {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {u : α → FormulaTable}
    (hc : ComputableInPolyTime M e encUnary)
    (hu : ComputableInPolyTime u e encFormulaTable) (pos : ∀ z, 0 < M z) :
    ComputableInPolyTime (fun z => assemble (M z) (u z)) e (encList encJob) := by
  have poly_events := poly_events_of hc hu
  have tree : ComputableInPolyTime (fun z => 3^(depth (M z)-start (M z))) e
      encUnary := by
    have eq : (fun z => 3^(depth (M z)-start (M z))) = leaves ∘ M :=
      funext fun z => (leaves_eq (pos z)).symm
    rw [eq]
    exact poly_leaves.comp hc
  have frontTime := poly_front_of (poly_roots.comp hc) tree (poly_unitHeight.comp hc)
  let w := fun φ => events (M φ) (u φ)
  have hn := poly_steps.comp hc
  have time := poly_join (poly_endSlot.comp hc) (poly_duration (w := w) hn poly_events)
    frontTime (poly_make (w := w) hn (poly_rows.comp hc) poly_events)
  simp only [assemble]
  simp only [Function.comp_def,w] at time
  exact time

theorem poly_schedule :
    ComputableInPolyTime schedule encCNF (encList encJob) :=
  poly_assemble_of ClauseInput.poly_count ClauseInput.poly_sourceTable
    (fun z => (ClauseInput.count_bounds z).1)

theorem poly_binary_jobs {α : Type} {e : α ↪ List Bool} {s : α → List Job}
    (hs : ComputableInPolyTime s e (encList encJob)) :
    ComputableInPolyTime s e (encList encBinaryJob) := by
  have p := fst encUnary (encProd encUnary encUnary)
  have q := snd encUnary (encProd encUnary encUnary)
  have convert : ComputableInPolyTime (fun j : Job => j) encJob encBinaryJob :=
    (unary_to_binary.comp p).prod
      ((unary_to_binary.comp q.fst').prod (unary_to_binary.comp q.snd'))
  have t := mapWith (convert.comp (snd e encJob)) id' hs
  change ComputableInPolyTime (fun x => (s x).map id) e (encList encBinaryJob) at t
  simpa only [List.map_id] using t

theorem poly_inputSize : ComputableInPolyTime ClauseInput.inputSize encCNF encUnary := by
  have h : ComputableInPolyTime (fun φ => (toThreeSAT φ).length) encCNF encUnary :=
    CNF.computableInPolyTime_length (encV := encNat) computableInPolyTime_toThreeSAT
  have eq : ClauseInput.inputSize = fun φ => max 2 (toThreeSAT φ).length := by
    funext φ
    simp [ClauseInput.inputSize,toThreeSAT,CNF.relabel]
  rw [eq]
  polytime

theorem poly_combine {d K : CNF ℕ → ℕ} {l : CNF ℕ → List Job}
    (hd : ComputableInPolyTime d encCNF encUnary)
    (hk : ComputableInPolyTime K encCNF encUnary)
    (hl : ComputableInPolyTime l encCNF (encList encJob)) :
    ComputableInPolyTime (fun φ => (d φ,K φ,l φ)) encCNF encQuery :=
  (unary_to_binary.comp hd).prod ((unary_to_binary.comp hk).prod (poly_binary_jobs hl))

def reduce (f : CNF ℕ → CNF ℕ) (C : ℕ) (φ : CNF ℕ) : Query :=
  (C * Nat.clog 2 (ClauseInput.inputSize φ), Basic.peak (count (f φ)), schedule (f φ))

end DSA.Hardness.Wire
