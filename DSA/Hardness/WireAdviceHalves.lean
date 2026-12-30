/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireTwinSchedule
public import DSA.Hardness.WireAdviceReduction
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime


open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity

namespace Advice

theorem twin_base {M V : ℕ} {F : Formula M V} {u : FormulaTable}
    (tab : Represents u F) (hM : 0 < M) :
    let K := Basic.peak M
    let N := Fill.slots M
    let c := 210*Basic.bits M+1
    let s := assemble M u
    let r := twinSchedule M u
    Certificate (2*K) (halves c s) (r.map Prod.snd) ∧
    Certificate (2*K) (halves c (fill K N s)) (filledBottoms (2*K) N r) := by
  have eq : Fill.slots M = (Basic.output F hM).T+1 := by
    rw [Fill.slots,endSlot,roots,firstSize,(Basic.counts _ _).2]
    omega
  rw [eq]
  obtain ⟨jobs,fit⟩ := twinSchedule_correct tab hM
  exact twin_certificates (Basic.exact_peak F hM) (Nat.succ_pos _) jobs fit

def twinList (φ : CNF ℕ) := twinSchedule (count φ) (sourceTable φ)

theorem poly_twinList :
    ComputableInPolyTime twinList encCNF (encList (encProd encJob encUnary)) :=
  poly_twinSchedule poly_count poly_sourceTable

theorem poly_filledTwins :
    ComputableInPolyTime (fun φ => filledBottoms (2*ClauseInput.peak φ)
      (Fill.slots (count φ)) (twinList φ)) encCNF (encList encUnary) :=
  poly_filledBottoms (unary_mul' (const 2) poly_pk) poly_slot_count poly_twinList

theorem twin_both (φ : CNF ℕ) :
    let K := ClauseInput.peak φ
    let N := Fill.slots (count φ)
    let c := cutoff .halves (count φ)
    let r := twinList φ
    Certificate (2*K) (halves c (schedule φ)) (r.map Prod.snd) ∧
    Certificate (2*K) (halves c (Fill.schedule φ)) (filledBottoms (2*K) N r) := by
  have tab : Represents (sourceTable φ) (ClauseInput.source φ) :=
    ⟨sourceTable_length φ,sourceTable_eq φ⟩
  exact twin_base tab (count_bounds φ).1

theorem program (kind : Mode) (full : Bool) : ∃ v, Program kind full v := by
  by_cases ne : kind ≠ .halves
  · exact split_program ne full
  have eq := not_ne_iff.mp ne
  subst kind
  cases full
  · exact ⟨_,poly_bottoms poly_twinList,fun φ => (twin_both φ).1⟩
  · exact ⟨_,poly_filledTwins,fun φ => (twin_both φ).2⟩

/-- All three kinds of supplied packing, with or without constant
load, have the same exclusion rates. -/
theorem all_modes : ∃ C : ℕ, ∀ kind full, Bounds kind full C := by
  obtain ⟨_,L,p,h⟩ := arithmetic_source
  refine ⟨multiplier L p beta,fun kind full => ?_⟩
  obtain ⟨_,prog⟩ := program kind full
  exact prog.bounds h

end Advice
end DSA.Hardness.Wire
