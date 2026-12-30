/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.WrappedDeBruijnSATVerifier
import all CslibFrontier.Computability.PCP.WrappedDeBruijnSATVerifier
public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
import CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Tactic.PolyTime
public import DSA.NearLinear.BinaryAffineReedSolomon
public import DSA.NearLinear.WrappedDeBruijnConstraintTerms

import all CslibFrontier.Computability.PCP.WrappedDeBruijnVerifier

public section

namespace Cslib.PCP

open BinaryField Cslib.Complexity Cslib.Logic.PL Probability
open scoped ENNReal

/-- The field width in bits, which caps every reply read by the SAT verifier. -/
def wrappedDeBruijnSATVerifierReplyWidth (φ : CNF ℕ) : ℕ :=
  (wrappedDeBruijnSATVerifierInput φ).modulusTail.length

/-- The verifier selects the smallest binary field exceeding the padded consistency threshold. -/
theorem wrappedDeBruijnSATVerifierReplyWidth_eq (φ : CNF ℕ) :
    let points := 2 ^ (Nat.clog 2 (max (wrappedDeBruijnSATLayerRequest φ) 2) +
      (wrappedDeBruijnSATLabelWidth φ + 1) + 2)
    wrappedDeBruijnSATVerifierReplyWidth φ = Nat.log 2 (3700 * (points - 1)) + 1 := by
  intro points
  unfold wrappedDeBruijnSATVerifierReplyWidth wrappedDeBruijnSATVerifierInput
  simp only [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
    List.length_ofFn, BitString.length_enumList, (wrappedDeBruijnClockTail_spec _).1]
  rw [length_wrappedDeBruijnVerifierModulusTail (show 1 < points from
    Nat.one_lt_two_pow (by omega))]
  rfl

private theorem length_slots_wrappedDeBruijnSATVerifierInput (φ : CNF ℕ) :
    (wrappedDeBruijnSATVerifierInput φ).slots.length = 18 := by
  unfold wrappedDeBruijnSATVerifierInput
  rw [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
    List.length_ofFn]

private def wrappedDeBruijnSATVerifierTermsAt (φ : CNF ℕ) (point : List Bool) :
    List PolynomialTerm :=
  let p := wrappedDeBruijnSATVerifierInput φ
  wrappedDeBruijnConstraintTermsAt
    (wrappedDeBruijnClockTail (wrappedDeBruijnSATLayerRequest φ)) p.modulusTail
    (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ)) [[false], [true]]
    p.roots (wrappedDeBruijnSATVerifierAccepts φ) point

private theorem evalPolynomialWords_wrappedDeBruijnSATVerifierTermsAt (φ : CNF ℕ)
    (point : List Bool) (labels : List (List Bool))
    (hlen : labels.length = (wrappedDeBruijnSATVerifierInput φ).slots.length) :
    let p := wrappedDeBruijnSATVerifierInput φ
    let table := powerMulTable (p.modulusTail ++ [true])
    evalPolynomialWords table (wrappedDeBruijnSATVerifierTermsAt φ point) (labels ++ [point]) =
      evalPolynomialWords table p.terms (labels ++ [point]) := by
  let p := wrappedDeBruijnSATVerifierInput φ
  let clock := wrappedDeBruijnClockTail (wrappedDeBruijnSATLayerRequest φ)
  let order := wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ)
  let accepts := wrappedDeBruijnSATVerifierAccepts φ
  let _ : Fact (Irreducible (polyOfBits (p.modulusTail ++ [true]))) :=
    ⟨irreducible_wrappedDeBruijnCompiledAffineInput clock (wrappedDeBruijnSATLabelWidth φ + 1)
      order [[false], [true]] accepts 0 0⟩
  have h := evalPolynomialWords_wrappedDeBruijnConstraintTermsAt clock p.modulusTail order
    [[false], [true]] p.roots accepts point labels
    (hlen.trans (length_slots_wrappedDeBruijnSATVerifierInput φ))
  simpa only [wrappedDeBruijnSATVerifierTermsAt, wrappedDeBruijnSATVerifierInput,
    wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput, p, clock, order,
    accepts] using h

/-- Prepare the SAT verifier from the formula and tape, specializing the address interpolation
at the tape's point and computing the leaf and comparison data. -/
def wrappedDeBruijnSATVerifierTapePlan (φ : CNF ℕ) (tape : List Bool) :
    BinaryAffinePairedTapePlan :=
  let p := wrappedDeBruijnSATVerifierInput φ
  let point := (⟨p.modulusTail, p.modulusTail.length, p.roots, tape⟩ :
    BinaryEvaluationInput).address
  binaryAffineCanonicalPairedTapePlan
    {p with terms := wrappedDeBruijnSATVerifierTermsAt φ point} 2 tape

/-- Compute the SAT verifier's Boolean decision on the supplied tape and replies. -/
def wrappedDeBruijnSATVerifierDecision (φ : CNF ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : Bool :=
  (wrappedDeBruijnSATVerifierTapePlan φ tape).decision reply

/-- Evaluating the prepared plan gives the fixed-tape verdict. -/
theorem wrappedDeBruijnSATVerifierDecision_eq_plan (φ : CNF ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    wrappedDeBruijnSATVerifierDecision φ tape reply =
      (wrappedDeBruijnSATVerifierTapePlan φ tape).decision reply := by
  rw [wrappedDeBruijnSATVerifierDecision]

/-- The SAT verifier consumes no private coins on a supplied tape with fixed replies. -/
theorem run_wrappedDeBruijnSATVerifierOnTape_eq_pure (φ : CNF ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (wrappedDeBruijnSATVerifierOnTape φ tape).run (fun q => pure (reply q)) =
      pure (wrappedDeBruijnSATVerifierDecision φ tape reply) := by
  rw [wrappedDeBruijnSATVerifierDecision, wrappedDeBruijnSATVerifierTapePlan,
    binaryAffineCanonicalPairedTapePlan_decision, binaryAffineCanonicalPairedDecision_congr_terms _
      _ _ _ _ (evalPolynomialWords_wrappedDeBruijnSATVerifierTermsAt φ _)]
  exact run_binaryAffineCanonicalPairedReedSolomonCheckOnTape_eq_pure
    wrappedDeBruijnSATVerifierInput (fun _ => 2) φ tape reply

/-- The formula and tape determine a list covering every query the verifier can make. -/
def wrappedDeBruijnSATVerifierRequests (φ : CNF ℕ) (tape : List Bool) :
    List (AffineProximityWordOp Bool Bool × List Bool) :=
  binaryAffineCanonicalPairedRequests (wrappedDeBruijnSATVerifierInput φ) tape

/-- The plan retains the verifier's ordered requests and field width. -/
theorem wrappedDeBruijnSATVerifierTapePlan_requests_and_width (φ : CNF ℕ) (tape : List Bool) :
    (wrappedDeBruijnSATVerifierTapePlan φ tape).requests =
      wrappedDeBruijnSATVerifierRequests φ tape ∧
      (wrappedDeBruijnSATVerifierTapePlan φ tape).comparisons.modulusTail.length =
        wrappedDeBruijnSATVerifierReplyWidth φ := by
  simp only [wrappedDeBruijnSATVerifierTapePlan, wrappedDeBruijnSATVerifierRequests,
    wrappedDeBruijnSATVerifierReplyWidth, binaryAffineCanonicalPairedTapePlan_requests,
    binaryAffineCanonicalPairedTapePlan_modulusTail, and_self]

/-- The list has at most 276 entries. The vanishing and affine comparisons share their
request to the comparison channel. -/
theorem length_wrappedDeBruijnSATVerifierRequests_le (φ : CNF ℕ) (tape : List Bool) :
    (wrappedDeBruijnSATVerifierRequests φ tape).length ≤ 276 := by
  simpa only [wrappedDeBruijnSATVerifierRequests, length_slots_wrappedDeBruijnSATVerifierInput,
    Nat.reduceAdd] using
    length_binaryAffineCanonicalPairedRequests_le (wrappedDeBruijnSATVerifierInput φ) tape

/-- Every oracle query of the fixed-tape SAT verifier belongs to the request list. -/
theorem queriesSatisfy_wrappedDeBruijnSATVerifierOnTape (φ : CNF ℕ) (tape : List Bool) :
    (wrappedDeBruijnSATVerifierOnTape φ tape).QueriesSatisfy
      (· ∈ wrappedDeBruijnSATVerifierRequests φ tape) :=
  queriesSatisfy_binaryAffineCanonicalPairedReedSolomonCheckOnTape
    wrappedDeBruijnSATVerifierInput (fun _ => 2) φ tape

/-- Two fixed oracles agreeing on the capped replies to the listed requests give identical
runs on the supplied tape. -/
theorem run_wrappedDeBruijnSATVerifierOnTape_congr (φ : CNF ℕ) (tape : List Bool)
    {left right : AffineProximityWordOp Bool Bool × List Bool → List Bool}
    (h : ∀ q ∈ wrappedDeBruijnSATVerifierRequests φ tape,
      (left q).take (wrappedDeBruijnSATVerifierReplyWidth φ) =
        (right q).take (wrappedDeBruijnSATVerifierReplyWidth φ)) :
    (wrappedDeBruijnSATVerifierOnTape φ tape).run (fun q => pure (left q)) =
      (wrappedDeBruijnSATVerifierOnTape φ tape).run (fun q => pure (right q)) := by
  have htake (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
      (wrappedDeBruijnSATVerifierOnTape φ tape).run
        (fun q => pure ((reply q).take (wrappedDeBruijnSATVerifierReplyWidth φ))) =
      (wrappedDeBruijnSATVerifierOnTape φ tape).run (fun q => pure (reply q)) :=
    run_binaryAffineCanonicalPairedReedSolomonCheckOnTape_take
      wrappedDeBruijnSATVerifierInput (fun _ => 2) φ tape reply
  rw [← htake left, ← htake right]
  unfold ProbOracleComp.run
  apply OracleComp.QueriesSatisfy.interpret_congr
    (queriesSatisfy_wrappedDeBruijnSATVerifierOnTape φ tape)
  rintro (q | q) hq
  · rfl
  · exact congrArg pure (h q hq)

/-- The fixed-tape verdict depends only on the capped replies to its listed requests. -/
theorem wrappedDeBruijnSATVerifierDecision_congr (φ : CNF ℕ) (tape : List Bool)
    {left right : AffineProximityWordOp Bool Bool × List Bool → List Bool}
    (h : ∀ q ∈ wrappedDeBruijnSATVerifierRequests φ tape,
      (left q).take (wrappedDeBruijnSATVerifierReplyWidth φ) =
        (right q).take (wrappedDeBruijnSATVerifierReplyWidth φ)) :
    wrappedDeBruijnSATVerifierDecision φ tape left =
      wrappedDeBruijnSATVerifierDecision φ tape right := by
  have hr := run_wrappedDeBruijnSATVerifierOnTape_congr φ tape h
  rw [run_wrappedDeBruijnSATVerifierOnTape_eq_pure,
    run_wrappedDeBruijnSATVerifierOnTape_eq_pure] at hr
  apply Set.singleton_injective (α := Bool)
  simpa only [ProbComp.eval_pure, PMF.support_pure] using
    congrArg (fun p : ProbComp Bool => (ProbComp.eval p).support) hr

/-- With fixed replies the verifier's only randomness is the choice of its tape. -/
theorem eval_run_wrappedDeBruijnSATVerifier_eq_map (φ : CNF ℕ)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    ProbComp.eval ((wrappedDeBruijnSATVerifier φ).run (fun q => pure (reply q))) =
      (BitString.uniformList (wrappedDeBruijnSATVerifierTapeLength φ)).map
        (fun tape => wrappedDeBruijnSATVerifierDecision φ tape reply) := by
  simp only [eval_run_wrappedDeBruijnSATVerifier_eq_onTape,
    run_wrappedDeBruijnSATVerifierOnTape_eq_pure, ProbComp.eval_pure, PMF.map, Function.comp_def]

/-- A verifier outcome has probability equal to its fraction of the enumerated tapes. -/
theorem eval_run_wrappedDeBruijnSATVerifier_apply (φ : CNF ℕ)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) (verdict : Bool) :
    let width := wrappedDeBruijnSATVerifierTapeLength φ
    (ProbComp.eval ((wrappedDeBruijnSATVerifier φ).run (fun q => pure (reply q)))) verdict =
      ((BitString.enumList width).countP
        (fun tape => wrappedDeBruijnSATVerifierDecision φ tape reply == verdict) : ℝ≥0∞) /
        2 ^ width := by
  intro width
  rw [eval_run_wrappedDeBruijnSATVerifier_eq_map, BitString.uniformList_map_apply,
    BitString.countP_enumList]
  simp only [beq_iff_eq, width]

section Computability

open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] wrappedDeBruijnSATLayerRequest wrappedDeBruijnSATLabelWidth
  wrappedDeBruijnClockTail wrappedDeBruijnClockOrder

private theorem computableInPolyTime_wrappedDeBruijnSATVerifierAccepts :
    ComputableInPolyTime
      (fun (((φ, layer), payload), colors) =>
        wrappedDeBruijnSATVerifierAccepts φ layer payload colors)
      (encProd (encProd (encProd encCNF encUnary) encBits) (encPi encUnary)) encBool := by
  have h := computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts (enc := encCNF)
    computableInPolyTime_wrappedDeBruijnSATClauses
    (unary_add' computableInPolyTime_wrappedDeBruijnSATLabelWidth (const 1))
    (computableInPolyTime_wrappedDeBruijnClockOrder.comp
      computableInPolyTime_wrappedDeBruijnSATLayerRequest)
  simpa only [wrappedDeBruijnSATVerifierAccepts, Function.comp_apply] using h

private theorem computableInPolyTime_wrappedDeBruijnSATVerifierInput :
    ComputableInPolyTime wrappedDeBruijnSATVerifierInput encCNF BinaryAffineVerifierInput.enc := by
  have hlayers := computableInPolyTime_wrappedDeBruijnSATLayerRequest
  have hbudget : PolyBounded (fun φ => (encCNF φ).length) (fun φ =>
      2 ^ ((wrappedDeBruijnClockTail (wrappedDeBruijnSATLayerRequest φ)).length +
        (wrappedDeBruijnSATLabelWidth φ + 1) + 2)) := by
    refine (polyBounded_wrappedDeBruijnSATRequestedVertices.mul (PolyBounded.const 4)).mono ?_
    intro φ
    simpa only [Nat.add_assoc, Nat.reduceAdd] using
      packedSize_selectedClock_le (wrappedDeBruijnSATLayerRequest φ)
        (wrappedDeBruijnSATLabelWidth φ + 1)
  have h := computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput (enc := encCNF)
    (computableInPolyTime_wrappedDeBruijnClockTail.comp hlayers)
    (unary_add' computableInPolyTime_wrappedDeBruijnSATLabelWidth (const 1))
    (computableInPolyTime_wrappedDeBruijnClockOrder.comp hlayers)
    (const 0) (const 0) computableInPolyTime_wrappedDeBruijnSATClauses hbudget
  refine h.of_enc_eq fun φ => ?_
  simp only [wrappedDeBruijnSATVerifierInput, wrappedDeBruijnSATVerifierAccepts,
    Function.comp_apply]

/-- The unary tape length can be prepared in polynomial time. -/
theorem computableInPolyTime_wrappedDeBruijnSATVerifierTapeLength :
    ComputableInPolyTime wrappedDeBruijnSATVerifierTapeLength encCNF encUnary := by
  have h := computableInPolyTime_reedSolomonTapeBudget.comp (length_bits.comp
    (BinaryAffineVerifierInput.enc_modulusTail_polyTime
      computableInPolyTime_wrappedDeBruijnSATVerifierInput))
  exact h.of_enc_eq fun _ => by
    simp only [wrappedDeBruijnSATVerifierTapeLength, Function.comp_apply]

/-- Preparation of a tape's executable plan takes polynomial time in the supplied formula and
tape. This bound includes evaluation of the address indicators and the vanishing factor. -/
theorem computableInPolyTime_wrappedDeBruijnSATVerifierTapePlan :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => wrappedDeBruijnSATVerifierTapePlan p.1 p.2)
      (encProd encCNF encBits) BinaryAffinePairedTapePlan.enc := by
  let input := encProd encCNF encBits
  let hf := fst encCNF encBits
  let htape := snd encCNF encBits
  have hp := computableInPolyTime_wrappedDeBruijnSATVerifierInput.comp hf
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime hp
  have hroots := BinaryAffineVerifierInput.enc_roots_polyTime hp
  have hpoint := BinaryEvaluationInput.computableInPolyTime_address.comp
    (BinaryEvaluationInput.enc_mk_polyTime htail (length_bits.comp htail) hroots htape)
  have hlayers := computableInPolyTime_wrappedDeBruijnSATLayerRequest
  have htransport : ComputableInPolyTime
      (fun (t : (((CNF ℕ × List Bool) × ℕ) × List Bool) × (Fin 3 → ℕ)) =>
        (((t.1.1.1.1, t.1.1.2), t.1.2), t.2))
      (encProd (encProd (encProd input encUnary) encBits) (encPi encUnary))
      (encProd (encProd (encProd encCNF encUnary) encBits) (encPi encUnary)) := by
    let withLayer := encProd input encUnary
    let middle := encProd withLayer encBits
    let color := encPi (Index := Fin 3) encUnary
    have ha := (hf.comp (fst input encUnary)).prod (snd input encUnary)
    have hb := (ha.comp (fst withLayer encBits)).prod (snd withLayer encBits)
    exact (hb.comp (fst middle color)).prod (snd middle color)
  have haccepts : ComputableInPolyTime
      (fun (((p, layer), payload), colors) =>
        wrappedDeBruijnSATVerifierAccepts p.1 layer payload colors)
      (encProd (encProd (encProd input encUnary) encBits) (encPi encUnary)) encBool := by
    refine (computableInPolyTime_wrappedDeBruijnSATVerifierAccepts.comp htransport).of_enc_eq ?_
    rintro ⟨⟨⟨⟨φ, tape⟩, layer⟩, payload⟩, colors⟩
    rfl
  have hterms := computableInPolyTime_wrappedDeBruijnConstraintTermsAt
    (accepts := fun p : CNF ℕ × List Bool => wrappedDeBruijnSATVerifierAccepts p.1)
    (computableInPolyTime_wrappedDeBruijnClockTail.comp (hlayers.comp hf)) htail
    (computableInPolyTime_wrappedDeBruijnClockOrder.comp (hlayers.comp hf))
    (const [[false], [true]]) hroots hpoint haccepts
  have h := computableInPolyTime_binaryAffineCanonicalPairedTapePlan
    (BinaryAffineVerifierInput.enc_mk_polyTime htail hroots
      (BinaryAffineVerifierInput.enc_slots_polyTime hp) hterms
      (BinaryAffineVerifierInput.enc_labelingWidth_polyTime hp)
      (BinaryAffineVerifierInput.enc_quotientWidth_polyTime hp)
      (BinaryAffineVerifierInput.enc_pointWidth_polyTime hp)) (const 2) htape
  refine h.of_enc_eq ?_
  rintro ⟨φ, tape⟩
  simp only [wrappedDeBruijnSATVerifierTapePlan, wrappedDeBruijnSATVerifierTermsAt,
    Function.comp_apply]

end Computability

private theorem reedSolomon_rank_and_tape_count_le_of_threshold_le
    {rank threshold size K : ℕ} (hK : K.size ≤ 28) (hpos : 0 < threshold)
    (hrank : rank ≤ Nat.log 2 threshold + 1)
    (hthreshold : threshold ≤ K * (size + 1) * (size.size + 1) ^ 2) :
    rank ≤ 64 * (size.size + 1) ∧
      2 ^ reedSolomonTapeBudget rank ≤ (2 * K * 130 ^ 4) * (size + 1) * (size.size + 1) ^ 6 := by
  let L := size.size + 1
  have hfield : 2 ^ rank ≤ 2 * threshold := by
    calc 2 ^ rank ≤ 2 ^ (Nat.log 2 threshold + 1) := Nat.pow_le_pow_right (by decide) hrank
      _ = 2 * 2 ^ Nat.log 2 threshold := by rw [pow_succ']
      _ ≤ 2 * threshold := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hpos.ne')
  have hbits : rank ≤ 64 * L := by
    have hrankSize : rank ≤ threshold.size := by
      rw [Nat.size_eq_log_two_add_one hpos.ne']
      exact hrank
    have h : rank ≤ (K * (size + 1) * L ^ 2).size :=
      hrankSize.trans (Nat.size_le_size hthreshold)
    have hmul := Nat.size_mul_le (K * (size + 1)) (L ^ 2)
    have hleft := Nat.size_mul_le K (size + 1)
    have hsucc : (size + 1).size ≤ size.size + 2 := Nat.size_add_le size 1
    have hpow := Nat.size_pow_le L 2
    have hL := Nat.size_le_self L
    omega
  refine ⟨hbits, ?_⟩
  calc
    2 ^ reedSolomonTapeBudget rank
      ≤ 2 ^ rank * (2 * (rank + 1)) ^ 4 := two_pow_reedSolomonTapeBudget_le rank
    _ ≤ (2 * (K * (size + 1) * L ^ 2)) * (130 * L) ^ 4 :=
      Nat.mul_le_mul (hfield.trans (Nat.mul_le_mul_left _ hthreshold))
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

private theorem wrappedDeBruijnSATVerifier_replyWidth_and_tape_count_le :
    ∃ C : ℕ, ∀ φ : CNF ℕ,
      let size := φ.length + φ.vars.length
      wrappedDeBruijnSATVerifierReplyWidth φ ≤ 64 * (size.size + 1) ∧
        2 ^ wrappedDeBruijnSATVerifierTapeLength φ ≤ C * (size + 1) * (size.size + 1) ^ 6 := by
  let K := 14800 * 8192
  refine ⟨2 * K * 130 ^ 4, fun φ => ?_⟩
  let size := φ.length + φ.vars.length
  let L := size.size + 1
  let rank := (wrappedDeBruijnSATVerifierInput φ).modulusTail.length
  let vertices :=
    2 ^ (wrappedDeBruijnSATLabelWidth φ + 2) * max (wrappedDeBruijnSATLayerRequest φ) 2
  let threshold := 3700 * (vertices * 4)
  have hthreshold : threshold ≤ K * (size + 1) * L ^ 2 := by
    calc
      threshold = 14800 * vertices := by
        dsimp only [threshold]
        ring
      _ ≤ 14800 * (8192 * (size + 1) * L ^ 2) :=
        Nat.mul_le_mul_left _ (wrappedDeBruijnSATRequestedVertices_le φ)
      _ = _ := by
        dsimp only [K]
        ring
  have hpos : 0 < threshold := by unfold threshold vertices; positivity
  have hrank : rank ≤ Nat.log 2 threshold + 1 := by
    exact length_wrappedDeBruijnCompiledAffineInput_modulusTail_le_selectedClock
      (wrappedDeBruijnSATLayerRequest φ) (wrappedDeBruijnSATLabelWidth φ + 1)
      [[false], [true]] (wrappedDeBruijnSATVerifierAccepts φ) 0 0
  exact reedSolomon_rank_and_tape_count_le_of_threshold_le (rank := rank) (size := size)
    (by decide : K.size ≤ 28) hpos hrank hthreshold

/-- Every reply needs at most logarithmically many bits in the total number of clauses and
literal occurrences. -/
theorem wrappedDeBruijnSATVerifierReplyWidth_le (φ : CNF ℕ) :
    wrappedDeBruijnSATVerifierReplyWidth φ ≤ 64 * ((φ.length + φ.vars.length).size + 1) :=
  (wrappedDeBruijnSATVerifier_replyWidth_and_tape_count_le.choose_spec φ).1

/-- Every fixed reply function on a no-instance rejects an inverse-polylogarithmic fraction
of the enumerated tapes, expressed by cross-multiplying the two natural counts. -/
theorem two_pow_le_countRejected_wrappedDeBruijnSATVerifier (φ : CNF ℕ) (hφ : φ ∉ SAT)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let t := wrappedDeBruijnSATVerifierTapeLength φ
    let L := (φ.length + φ.vars.length).size + 1
    2 ^ t ≤ (380 * 130 ^ 10 * L ^ 10) *
      (BitString.enumList t).countP (fun tape => wrappedDeBruijnSATVerifierDecision φ tape reply ==
        false) := by
  intro t L
  let points := 2 ^ (Nat.clog 2 (max (wrappedDeBruijnSATLayerRequest φ) 2) +
    (wrappedDeBruijnSATLabelWidth φ + 1) + 2)
  let h := Nat.log 2 (3700 * (points - 1)) + 2
  let R := (BitString.enumList t).countP fun tape =>
    wrappedDeBruijnSATVerifierDecision φ tape reply == false
  have hrej := (wrappedDeBruijnSATVerifier_correct φ).2 hφ reply
  rw [eval_run_wrappedDeBruijnSATVerifier_apply] at hrej
  change (1 : ℝ≥0∞) / (380 * (2 * (h : ℝ≥0∞)) ^ 10) ≤ (R : ℝ≥0∞) / 2 ^ t at hrej
  have hreal : (1 : ℝ) / (380 * (2 * (h : ℝ)) ^ 10) ≤ (R : ℝ) / 2 ^ t := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (by finiteness : (R : ℝ≥0∞) / 2 ^ t ≠ ⊤) hrej
  have hh : 0 < h := by dsimp only [h]; omega
  have hc : 2 ^ t ≤ R * (380 * (2 * h) ^ 10) := by
    have he := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 380 * (2 * (h : ℝ)) ^ 10)
      (by positivity : (0 : ℝ) < 2 ^ t)).mp hreal
    rw [one_mul] at he
    exact_mod_cast he
  have hwidth : wrappedDeBruijnSATVerifierReplyWidth φ + 1 = h := by
    rw [wrappedDeBruijnSATVerifierReplyWidth_eq]
  have hrank := wrappedDeBruijnSATVerifierReplyWidth_le φ
  change wrappedDeBruijnSATVerifierReplyWidth φ ≤ 64 * L at hrank
  have hhL : 2 * h ≤ 130 * L := by
    have hL : 1 ≤ L := Nat.succ_pos _
    omega
  calc
    _ ≤ R * (380 * (2 * h) ^ 10) := hc
    _ ≤ R * (380 * (130 * L) ^ 10) :=
      Nat.mul_le_mul_left R (Nat.mul_le_mul_left 380 (Nat.pow_le_pow_left hhL _))
    _ = _ := by rw [Nat.mul_pow]; ring

section TapePlanSize

open Turing.MultiTapeTM

attribute [local irreducible] wrappedDeBruijnSATVerifierInput wrappedDeBruijnSATVerifierTermsAt

/-- For a tape in the verifier's sample space, the encoded plan has polylogarithmic size in the
number of clauses and literal occurrences. This includes the specialized affine terms. -/
theorem exists_encodedLength_wrappedDeBruijnSATVerifierTapePlan_le :
    ∃ C d : ℕ, ∀ (φ : CNF ℕ) (tape : List Bool),
      tape.length = wrappedDeBruijnSATVerifierTapeLength φ →
      (BinaryAffinePairedTapePlan.enc (wrappedDeBruijnSATVerifierTapePlan φ tape)).length ≤
        C * ((φ.length + φ.vars.length).size + 1) ^ d := by
  obtain ⟨C, d, hC⟩ := exists_encodedLength_binaryAffineCanonicalPairedTapePlan_le
  let K := 6175 * 325 + 403
  refine ⟨C * K ^ d, d, fun φ tape htape => ?_⟩
  let L := (φ.length + φ.vars.length).size + 1
  let p := wrappedDeBruijnSATVerifierInput φ
  let point := (⟨p.modulusTail, p.modulusTail.length, p.roots, tape⟩ :
    BinaryEvaluationInput).address
  have hwidth : p.modulusTail.length ≤ 64 * L := wrappedDeBruijnSATVerifierReplyWidth_le φ
  have hlen : tape.length ≤ 5 * p.modulusTail.length := by
    rw [htape]
    change reedSolomonTapeBudget p.modulusTail.length ≤ _
    unfold reedSolomonTapeBudget
    have := Nat.clog_le_self 2 (p.modulusTail.length - 5)
    omega
  have hterms : (encList PolynomialTerm.enc (wrappedDeBruijnSATVerifierTermsAt φ point)).length ≤
      6175 * (4 * p.modulusTail.length + 69) := by
    unfold wrappedDeBruijnSATVerifierTermsAt
    exact encodedLength_wrappedDeBruijnConstraintTermsAt_le
      (wrappedDeBruijnClockTail (wrappedDeBruijnSATLayerRequest φ)) p.modulusTail
      (wrappedDeBruijnClockOrder (wrappedDeBruijnSATLayerRequest φ)) [[false], [true]]
      p.roots (wrappedDeBruijnSATVerifierAccepts φ) point (by decide)
  have hsize : p.modulusTail.length + p.slots.length +
      (encList PolynomialTerm.enc (wrappedDeBruijnSATVerifierTermsAt φ point)).length +
      tape.length + 1 ≤ K * L := by
    have hslots : p.slots.length = 18 := length_slots_wrappedDeBruijnSATVerifierInput φ
    have hL : 1 ≤ L := Nat.succ_pos _
    dsimp only [K]
    omega
  rw [wrappedDeBruijnSATVerifierTapePlan]
  calc
    _ ≤ C * (p.modulusTail.length + p.slots.length +
        (encList PolynomialTerm.enc (wrappedDeBruijnSATVerifierTermsAt φ point)).length +
        tape.length + 1) ^ d :=
      hC {p with terms := wrappedDeBruijnSATVerifierTermsAt φ point} 2 tape
    _ ≤ C * (K * L) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize d)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

end TapePlanSize

open Turing.MultiTapeTM ComputableInPolyTime in
/-- All tapes of the required length can be enumerated in polynomial time. -/
theorem computableInPolyTime_wrappedDeBruijnSATVerifierTapes :
    ComputableInPolyTime (fun φ => BitString.enumList (wrappedDeBruijnSATVerifierTapeLength φ))
      encCNF (encList encBits) := by
  apply bitsEnumList_of_polyBounded computableInPolyTime_wrappedDeBruijnSATVerifierTapeLength
  obtain ⟨C, hC⟩ := two_pow_wrappedDeBruijnSATVerifierTapeLength_le
  refine PolyBounded.of_forall_le (C * 128) 7 fun φ => ?_
  have hlen : φ.length ≤ (encCNF φ).length := length_le_length_encList _ _
  have hvars := SAT.length_vars_le φ
  have hs : φ.length + φ.vars.length + 1 ≤ 2 * ((encCNF φ).length + 1) := by omega
  have hlog : (φ.length + φ.vars.length).size + 1 ≤ 2 * ((encCNF φ).length + 1) :=
    (Nat.add_le_add_right (Nat.size_le_self _) 1).trans hs
  calc
    _ ≤ C * (φ.length + φ.vars.length + 1) * ((φ.length + φ.vars.length).size + 1) ^ 6 := hC φ
    _ ≤ C * (2 * ((encCNF φ).length + 1)) * (2 * ((encCNF φ).length + 1)) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (Nat.pow_le_pow_left hlog _)
    _ = _ := by ring

end Cslib.PCP
