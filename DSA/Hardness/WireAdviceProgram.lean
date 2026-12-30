/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAdviceCertificates
public import DSA.Hardness.WireSplitPlaced
public import DSA.Hardness.WireFillTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime


open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity

namespace Advice

def jobs (full : Bool) (φ : CNF ℕ) := if full then Fill.schedule φ else schedule φ

/-- Only the added fields of the input are computed here. -/
structure Program (kind : Mode) (full : Bool) (bottoms : CNF ℕ → List ℕ) : Prop where
  time : ComputableInPolyTime bottoms encCNF (encList encUnary)
  valid : ∀ φ, proofList kind (ClauseInput.peak φ) (cutoff kind (count φ))
    (jobs full φ) (bottoms φ)

theorem poly_cutoff (kind : Mode) :
    ComputableInPolyTime (cutoff kind) encUnary encUnary := by
  cases kind
  · exact unary_add' (unary_mul' (const 210) poly_bits) (const 1)
  · exact unary_mul' (const 211) ((unary_clog_const 2).comp poly_peak)
  · exact unary_add' (unary_mul' (const 210) poly_bits) (const 1)

def splitList (kind : Mode) (φ : CNF ℕ) :=
  splitPlaced (count φ) (cutoff kind (count φ)) (sourceTable φ)

theorem poly_splitList (kind : Mode) :
    ComputableInPolyTime (splitList kind) encCNF (encList (encProd encJob encUnary)) :=
  poly_splitPlaced poly_count ((poly_cutoff kind).comp poly_count) poly_sourceTable

theorem poly_bottoms {s : CNF ℕ → List (Job × ℕ)}
    (hs : ComputableInPolyTime s encCNF (encList (encProd encJob encUnary))) :
    ComputableInPolyTime (fun φ => (s φ).map Prod.snd) encCNF (encList encUnary) :=
  mapWithInput hs (snd _ _).snd'

theorem split_base {M V c : ℕ} {F : Formula M V} {u : FormulaTable}
    (tab : Represents u F) (hM : 0 < M) (hc : 210*Basic.bits M+1 ≤ c) :
    let K := Basic.peak M
    let N := Fill.slots M
    let s := assemble M u
    let r := splitPlaced M c u
    Certificate K (pieces c s) (r.map Prod.snd) ∧
    Certificate K (pieces c (fill K N s)) (filledBottoms K N r) := by
  have eq : Fill.slots M = (Basic.output F hM).T+1 := by
    rw [Fill.slots,endSlot,roots,firstSize,(Basic.counts _ _).2]
    omega
  rw [eq]
  exact split_certificates (Basic.exact_peak F hM) (splitPlaced_fst M c u)
    (splitPlaced_correct tab hM hc)

theorem split_both {kind : Mode} (ne : kind ≠ .halves) (φ : CNF ℕ) :
    let K := ClauseInput.peak φ
    let N := Fill.slots (count φ)
    let c := cutoff kind (count φ)
    let r := splitList kind φ
    Certificate K (pieces c (schedule φ)) (r.map Prod.snd) ∧
    Certificate K (pieces c (Fill.schedule φ)) (filledBottoms K N r) := by
  have hc : 210*Basic.bits (count φ)+1 ≤ cutoff kind (count φ) := by
    cases kind
    · exact le_rfl
    · exact (Basic.scale (count_bounds φ).1).split_cutoff
    · contradiction
  have tab : Represents (sourceTable φ) (ClauseInput.source φ) :=
    ⟨sourceTable_length φ,sourceTable_eq φ⟩
  exact split_base tab (count_bounds φ).1 hc

theorem of_split {kind : Mode} (ne : kind ≠ .halves) {K c : ℕ} {s : List Job} {b : List ℕ}
    (h : Certificate K (pieces c s) b) : proofList kind K c s b := by
  cases kind
  · exact h
  · exact h
  · contradiction

theorem poly_pk : ComputableInPolyTime ClauseInput.peak encCNF encUnary := by
  have t := poly_peak.comp poly_count
  simp only [Function.comp_def] at t
  exact t

theorem poly_slot_count :
    ComputableInPolyTime (fun φ => Fill.slots (count φ)) encCNF encUnary := by
  have t := Fill.poly_slots.comp poly_count
  simp only [Function.comp_def] at t
  exact t

theorem poly_filled {r : CNF ℕ → List (Job × ℕ)}
    (hr : ComputableInPolyTime r encCNF (encList (encProd encJob encUnary))) :
    ComputableInPolyTime
      (fun φ => filledBottoms (ClauseInput.peak φ) (Fill.slots (count φ)) (r φ))
      encCNF (encList encUnary) :=
  poly_filledBottoms poly_pk poly_slot_count hr

theorem split_program {kind : Mode} (ne : kind ≠ .halves) (full : Bool) :
    ∃ b, Program kind full b := by
  cases full
  · exact ⟨_,poly_bottoms (poly_splitList kind),fun φ => of_split ne (split_both ne φ).1⟩
  · exact ⟨_,poly_filled (poly_splitList kind),fun φ => of_split ne (split_both ne φ).2⟩

end Advice
end DSA.Hardness.Wire
