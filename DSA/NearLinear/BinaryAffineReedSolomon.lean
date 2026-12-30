/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
import all CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
public import CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
public import DSA.NearLinear.BinaryAffineVerifier
public import DSA.NearLinear.ReedSolomonEncodedVerifier

public section

namespace Cslib.PCP

open BinaryField Probability Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal Polynomial

open scoped BinaryAffineVerifierInput

private theorem computableInPolyTime_canonicalExponents {I : Type} {input : I ↪ List Bool}
    {p : I → BinaryAffineVerifierInput} {answerDegree : I → ℕ}
    (hp : ComputableInPolyTime p input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat) :
    ComputableInPolyTime (fun x => canonicalLabelingExponent (p x)) input encNat ∧
      ComputableInPolyTime (fun x => canonicalQuotientExponent (p x) (answerDegree x))
        input encNat := by
  have hwidth := length_bits_comp (BinaryAffineVerifierInput.enc_modulusTail_polyTime hp)
  have hcutoff := binary_div' (binary_two_pow.comp hwidth) (const 8)
  have hroots := unary_to_binary.comp (BinaryAffineVerifierInput.enc_roots_polyTime hp).length_list'
  have hslots := unary_to_binary.comp (BinaryAffineVerifierInput.enc_slots_polyTime hp).length_list'
  exact ⟨binary_sub' hcutoff hroots,
    binary_sub' hcutoff (binary_mul' (binary_mul' hslots hdegree) (binary_sub' hroots (const 1)))⟩

private def reedSolomonTapeSubcheck {α β : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (check : α → ℕ → List (List (List Bool)) → List (List Bool) → List Bool → β)
    (p : α × List Bool) : β :=
  let tail := (prepare p.1).modulusTail
  check p.1 tail.length (BinaryField.powerMulTable (tail ++ [true])) (basisWords p.1) p.2

private def canonicalPairedLeafDecision (p : BinaryAffineVerifierInput)
    (data original shifted : PairedChannel) (tape : List Bool) (exponent : ℕ)
    (reply : PairedChannel × List Bool → List Bool) : Bool :=
  reedSolomonTapeSubcheck canonicalPreparation canonicalBasisWords
    (fun _ width table basis tape =>
      reedSolomonPairedLeafDecision data original shifted table
        (reedSolomonEncodedOnTapePlan width table basis tape) exponent reply) (p, tape)

/-- The comparison data, shared leaf plan, and shifts for one tape of the paired verifier. -/
structure BinaryAffinePairedTapePlan where
  /-- Data used for the vanishing and affine comparisons. -/
  comparisons : BinaryAffineTapeComparisons
  /-- The leaf shared by the tests of both Reed–Solomon words and their multiples. -/
  leaf : ReedSolomonLeafRequestPlan
  /-- The shift of the labeling word, in binary. -/
  labelingExponent : ℕ
  /-- The shift of the quotient word, in binary. -/
  quotientExponent : ℕ

namespace BinaryAffinePairedTapePlan

/-- The framed comparisons, leaf, and binary labeling shift, followed by the binary
quotient shift. -/
enc_structure enc : BinaryAffinePairedTapePlan where
  comparisons : BinaryAffineTapeComparisons.enc, leaf : ReedSolomonLeafRequestPlan.enc,
  labelingExponent : encNat, quotientExponent : encNat

/-- Evaluate the prepared plan using the given oracle replies. -/
def decision (plan : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : Bool :=
  let table := powerMulTable (plan.comparisons.modulusTail ++ [true])
  reedSolomonPairedLeafDecision (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))
    table plan.leaf plan.labelingExponent reply &&
  reedSolomonPairedLeafDecision (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) table plan.leaf plan.quotientExponent reply &&
  plan.comparisons.decision (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) reply

/-- A request is the framed sum-tagged channel followed by the raw address. -/
abbrev encRequest : AffineProximityWordOp Bool Bool × List Bool ↪ List Bool :=
  encProd (encSum (encSum encUnit encBool) (encSum encUnit (encSum encUnit encBool))) encBits

/-- Frame each request and its reply, then frame each such entry in lookup order. -/
abbrev encReplies :
    List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool) ↪ List Bool :=
  encList (encProd encRequest encBits)

/-- The ordered requests for both Reed–Solomon pairs followed by the comparisons. -/
def requests (p : BinaryAffinePairedTapePlan) :
    List (AffineProximityWordOp Bool Bool × List Bool) :=
  p.leaf.pairedRequests (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) ++
    (p.leaf.pairedRequests (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) ++
      p.comparisons.requests (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))))

/-- The request list is polynomial-time computable from the prepared plan. -/
theorem computableInPolyTime_requests :
    ComputableInPolyTime requests enc (encList encRequest) := by
  let channel := encSum (encSum encUnit encBool) (encSum encUnit (encSum encUnit encBool))
  have hleaf := enc_leaf_polyTime (id' (encIn := enc))
  have hcmp := enc_comparisons_polyTime (id' (encIn := enc))
  exact listAppend'
    ((ReedSolomonLeafRequestPlan.computableInPolyTime_pairedRequests channel
      (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))).comp hleaf)
    (listAppend'
      ((ReedSolomonLeafRequestPlan.computableInPolyTime_pairedRequests channel
        (.inr (.inr (.inl ()))) (.inr (.inr (.inr false))) (.inr (.inr (.inr true)))).comp hleaf)
      ((BinaryAffineTapeComparisons.computableInPolyTime_requests channel
        (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ())))).comp hcmp))

/-- The prepared verifier can be evaluated in polynomial time given a finite reply table.
An absent entry supplies the empty word. -/
theorem computableInPolyTime_decision :
    ComputableInPolyTime
      (fun p : BinaryAffinePairedTapePlan × List ((AffineProximityWordOp Bool Bool × List Bool) ×
        List Bool) => p.1.decision (fun q => (p.2.lookup q).getD []))
      (encProd enc encReplies) encBool := by
  let input := encProd enc encReplies
  have hp := fst enc encReplies
  have hcomparison := enc_comparisons_polyTime hp
  have hleaf := enc_leaf_polyTime hp
  have hlabeling := enc_labelingExponent_polyTime hp
  have hquotient := enc_quotientExponent_polyTime hp
  have htable : ComputableInPolyTime
      (fun p => powerMulTable (p.1.comparisons.modulusTail ++ [true])) input encTable :=
    computableInPolyTime_powerMulTable.comp
      (bitsAppend (BinaryAffineTapeComparisons.enc_modulusTail_polyTime hcomparison) (const [true]))
  have hreply : ComputableInPolyTime
      (fun (p : (BinaryAffinePairedTapePlan × List ((AffineProximityWordOp Bool Bool ×
        List Bool) × List Bool)) × (AffineProximityWordOp Bool Bool × List Bool)) =>
        (p.1.2.lookup p.2).getD []) (encProd input encRequest) encBits :=
    optionGetDWithInput
      (listLookup_with ((snd enc encReplies).comp (fst input encRequest))
        (snd input encRequest)) (const [])
  exact bool_and' (bool_and'
    (computableInPolyTime_reedSolomonPairedLeafDecision (Op := PairedChannel)
      (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) htable hleaf hlabeling hreply)
    (computableInPolyTime_reedSolomonPairedLeafDecision (Op := PairedChannel)
      (.inr (.inr (.inl ()))) (.inr (.inr (.inr false))) (.inr (.inr (.inr true)))
      htable hleaf hquotient hreply))
    (BinaryAffineTapeComparisons.computableInPolyTime_decision (Op := PairedChannel)
      (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) hcomparison hreply)

end BinaryAffinePairedTapePlan

/-- Prepare a fixed-tape plan, evaluating all address and root data before any reply is read.
The term list is supplied by the input, which can specialize it at the tape's point. -/
def binaryAffineCanonicalPairedTapePlan (p : BinaryAffineVerifierInput) (answerDegree : ℕ)
    (tape : List Bool) : BinaryAffinePairedTapePlan :=
  let canonical := canonicalPreparation p
  let width := p.modulusTail.length
  let table := powerMulTable (p.modulusTail ++ [true])
  ⟨canonical.tapeComparisons tape,
    reedSolomonEncodedOnTapePlan width table (canonicalBasisWords p)
      (tape.take canonical.labelingWidth),
    canonicalLabelingExponent p, canonicalQuotientExponent p answerDegree⟩

/-- The prepared tape reads replies in the field of the affine input. -/
theorem binaryAffineCanonicalPairedTapePlan_modulusTail (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool) :
    (binaryAffineCanonicalPairedTapePlan p answerDegree tape).comparisons.modulusTail =
      p.modulusTail := by
  simp only [binaryAffineCanonicalPairedTapePlan,
    (BinaryAffineVerifierInput.tapeComparisons_field_and_terms _ _).1, canonicalPreparation]

/-- Preparing the comparisons, leaf and shifts takes polynomial time in the encoded affine
input, binary degree bound and supplied tape. -/
theorem computableInPolyTime_binaryAffineCanonicalPairedTapePlan {I : Type}
    {input : I ↪ List Bool} {p : I → BinaryAffineVerifierInput} {answerDegree : I → ℕ}
    {tape : I → List Bool} (hp : ComputableInPolyTime p input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => binaryAffineCanonicalPairedTapePlan (p x) (answerDegree x)
      (tape x)) input BinaryAffinePairedTapePlan.enc := by
  have hcanon := canonicalPreparation_polyTime.comp hp
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime hp
  have hwidth := length_bits.comp htail
  have hleaf := computableInPolyTime_reedSolomonEncodedOnTapePlan hwidth
    (computableInPolyTime_powerMulTable.comp (bitsAppend htail (const [true])))
    (bitsSingles.comp hwidth)
    (bitsTakeWithInput htape (BinaryAffineVerifierInput.enc_labelingWidth_polyTime hcanon))
  obtain ⟨hlabeling, hquotient⟩ := computableInPolyTime_canonicalExponents hp hdegree
  exact BinaryAffinePairedTapePlan.enc_mk_polyTime
    (BinaryAffineVerifierInput.computableInPolyTime_tapeComparisons hcanon htape)
    hleaf hlabeling hquotient

/-- The size of the prepared plan is polynomial in the field width, encoded term list, slot
count and tape length. The number of roots only affects preprocessing. -/
theorem exists_encodedLength_binaryAffineCanonicalPairedTapePlan_le :
    ∃ C d : ℕ, ∀ (p : BinaryAffineVerifierInput) (answerDegree : ℕ) (tape : List Bool),
      (BinaryAffinePairedTapePlan.enc (binaryAffineCanonicalPairedTapePlan p
        answerDegree tape)).length ≤ C *
          (p.modulusTail.length + p.slots.length + (encList PolynomialTerm.enc p.terms).length +
            tape.length + 1) ^ d := by
  let input := encProd encBits encBits
  let width := length_bits.comp (fst encBits encBits)
  have hleaf := computableInPolyTime_reedSolomonEncodedOnTapePlan width
    (computableInPolyTime_powerMulTable.comp (bitsAppend (fst encBits encBits) (const [true])))
    (bitsSingles.comp width) (snd encBits encBits)
  obtain ⟨C, d, hlen⟩ := hleaf.polyBounded_length.exists_le
  refine ⟨32 + 2 * C * 2 ^ d, max 2 d, fun p degree tape => ?_⟩
  let w := p.modulusTail.length
  let s := w + p.slots.length + (encList PolynomialTerm.enc p.terms).length + tape.length + 1
  let p' := canonicalPreparation p
  have hleafSize := hlen (p.modulusTail, tape.take p'.labelingWidth)
  have hin : (input (p.modulusTail, tape.take p'.labelingWidth)).length + 1 ≤ 2 * s := by
    have ht : (tape.take p'.labelingWidth).length ≤ tape.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    simp only [input, length_encProd, encBits_apply]
    dsimp only [s, w]
    omega
  have hls := hleafSize.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hin d))
  have hlabel : (encNat (canonicalLabelingExponent p)).length ≤ w + 1 :=
    length_encNat_le_of_le_two_pow ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  have hquotient : (encNat (canonicalQuotientExponent p degree)).length ≤ w + 1 :=
    length_encNat_le_of_le_two_pow ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  have hprod : p.slots.length * (2 * w + 1) ≤ 2 * s ^ 2 := by
    have hslots : p.slots.length ≤ s := by dsimp only [s]; omega
    have hword : 2 * w + 1 ≤ 2 * s := by dsimp only [s]; omega
    exact (Nat.mul_le_mul hslots hword).trans_eq (by ring)
  have hs : 1 ≤ s := by dsimp only [s]; omega
  have hsq : s ≤ s ^ 2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right s hs
  have hsmall : 2 * (BinaryAffineTapeComparisons.enc (p'.tapeComparisons tape)).length +
      2 * (encNat (canonicalLabelingExponent p)).length +
      (encNat (canonicalQuotientExponent p degree)).length + 3 ≤ 32 * s ^ 2 := by
    rw [BinaryAffineVerifierInput.length_enc_tapeComparisons]
    simp only [p', canonicalPreparation]
    dsimp only [s, w] at hprod hsq ⊢
    omega
  calc
    _ ≤ 32 * s ^ 2 + (2 * C * 2 ^ d) * s ^ d := by
      rw [binaryAffineCanonicalPairedTapePlan, BinaryAffinePairedTapePlan.enc_apply]
      let leaf := reedSolomonEncodedOnTapePlan w (powerMulTable (p.modulusTail ++ [true]))
        (canonicalBasisWords p) (tape.take p'.labelingWidth)
      let n := (ReedSolomonLeafRequestPlan.enc leaf).length
      change n ≤ C * (2 * s) ^ d at hls
      simp only [BinaryAffinePairedTapePlan.encFields, length_encProd]
      calc
        _ = (2 * (BinaryAffineTapeComparisons.enc (p'.tapeComparisons tape)).length +
            2 * (encNat (canonicalLabelingExponent p)).length +
            (encNat (canonicalQuotientExponent p degree)).length + 3) + 2 * n := by
          dsimp only [n, leaf, p', w]
          omega
        _ ≤ 32 * s ^ 2 + 2 * (C * (2 * s) ^ d) :=
          Nat.add_le_add hsmall (Nat.mul_le_mul_left _ hls)
        _ = _ := by rw [Nat.mul_pow]; ring
    _ ≤ (32 + 2 * C * 2 ^ d) * s ^ max 2 d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right _ _)))

/-- Evaluate the canonical affine verifier as a Boolean function of the supplied tape
and fixed oracle replies. -/
def binaryAffineCanonicalPairedDecision (p : BinaryAffineVerifierInput) (answerDegree : ℕ)
    (tape : List Bool) (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : Bool :=
  let canonical := canonicalPreparation p
  canonical.decision (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) tape
    (canonicalPairedLeafDecision p (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))
      (tape.take canonical.labelingWidth) (canonicalLabelingExponent p) reply)
    (canonicalPairedLeafDecision p (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) (tape.take canonical.quotientWidth)
      (canonicalQuotientExponent p answerDegree) reply) reply

/-- The prepared plan preserves the two paired subchecks and both comparisons. -/
theorem binaryAffineCanonicalPairedTapePlan_decision (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (binaryAffineCanonicalPairedTapePlan p answerDegree tape).decision reply =
      binaryAffineCanonicalPairedDecision p answerDegree tape reply := by
  rw [binaryAffineCanonicalPairedDecision, BinaryAffineVerifierInput.decision_eq_tapeComparisons]
  simp only [binaryAffineCanonicalPairedTapePlan, BinaryAffinePairedTapePlan.decision,
    (BinaryAffineVerifierInput.tapeComparisons_field_and_terms _ _).1,
    canonicalPairedLeafDecision, reedSolomonTapeSubcheck, canonicalPreparation]

/-- The two Reed–Solomon checks are independent of the constraint terms. The complete decision
is preserved by replacing them with any terms that agree at the tape's point. -/
theorem binaryAffineCanonicalPairedDecision_congr_terms (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (terms : List PolynomialTerm)
    (hterms : ∀ labels : List (List Bool), labels.length = p.slots.length →
      let table := powerMulTable (p.modulusTail ++ [true])
      let values := labels ++ [(⟨p.modulusTail, p.modulusTail.length, p.roots, tape⟩ :
        BinaryEvaluationInput).address]
      evalPolynomialWords table terms values = evalPolynomialWords table p.terms values) :
    binaryAffineCanonicalPairedDecision {p with terms := terms} answerDegree tape reply =
      binaryAffineCanonicalPairedDecision p answerDegree tape reply := by
  unfold binaryAffineCanonicalPairedDecision
  exact (canonicalPreparation p).decision_congr_terms _ _ _ _ _ _ _ _ hterms

/-- On fixed replies, the canonical verifier returns the explicit Boolean decision
without drawing private coins. -/
theorem run_binaryAffineCanonicalPairedReedSolomonCheckOnTape_eq_pure {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)
    (tape : List Bool) (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape).run
      (fun q => pure (reply q)) =
      pure (binaryAffineCanonicalPairedDecision (prepare a) (answerDegree a) tape reply) := by
  unfold binaryAffineCanonicalPairedReedSolomonCheckOnTape binaryAffineCanonicalPairedDecision
    canonicalPairedLeafDecision
  exact run_binaryAffineCheckOnTape_eq_pure _ _ _ _ _ _ _ _ reply _ _
    (run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure _ _ _ _ _ _ _ _ reply)
    (run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure _ _ _ _ _ _ _ _ reply)

/-- The canonical fixed-tape verdict is unchanged when replies are truncated to the
field width. -/
theorem run_binaryAffineCanonicalPairedReedSolomonCheckOnTape_take {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let check := binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape
    check.run (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
      check.run (fun q => pure (reply q)) := by
  unfold binaryAffineCanonicalPairedReedSolomonCheckOnTape
  exact run_binaryAffineCheckOnTape_take _ _ _ _ _ _ _ _ reply
    (run_reedSolomonEncodedOracleCheckOnTapePaired_take _ _ _ _ _ _ _ _ reply)
    (run_reedSolomonEncodedOracleCheckOnTapePaired_take _ _ _ _ _ _ _ _ reply)

/-- A reply-independent list of the canonical verifier's requests on the supplied tape.
It includes both Reed–Solomon pairs and the shared affine and vanishing comparison reads. -/
def binaryAffineCanonicalPairedRequests (p : BinaryAffineVerifierInput) (tape : List Bool) :
    List (AffineProximityWordOp Bool Bool × List Bool) :=
  let canonical := canonicalPreparation p
  let labelingRequests := reedSolomonTapeSubcheck canonicalPreparation canonicalBasisWords
    (fun _ => reedSolomonEncodedPairedRequests (.inl (.inl ())) (.inl (.inr false))
      (.inl (.inr true))) (p, tape.take canonical.labelingWidth)
  let quotientRequests := reedSolomonTapeSubcheck canonicalPreparation canonicalBasisWords
    (fun _ => reedSolomonEncodedPairedRequests (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true)))) (p, tape.take canonical.quotientWidth)
  labelingRequests ++ (quotientRequests ++
    canonical.comparisonRequests (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) tape)

/-- The prepared plan preserves the ordered request list when only the terms are changed. -/
theorem binaryAffineCanonicalPairedTapePlan_requests (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool) (terms : List PolynomialTerm) :
    (binaryAffineCanonicalPairedTapePlan {p with terms := terms} answerDegree tape).requests =
      binaryAffineCanonicalPairedRequests p tape := by
  simp only [binaryAffineCanonicalPairedTapePlan, BinaryAffinePairedTapePlan.requests,
    BinaryAffineVerifierInput.tapeComparisons_requests, binaryAffineCanonicalPairedRequests,
    reedSolomonTapeSubcheck, canonicalPreparation, canonicalBasisWords,
    reedSolomonEncodedPairedRequests_eq_pairedRequests]
  exact congrArg (_ ++ ·) (congrArg (_ ++ ·)
    (BinaryAffineVerifierInput.comparisonRequests_set_terms (canonicalPreparation p)
      _ _ _ _ _))

/-- Every canonical fixed-tape run reads only its precomputed requests. -/
theorem queriesSatisfy_binaryAffineCanonicalPairedReedSolomonCheckOnTape {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) (tape : List Bool) :
    (binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape).QueriesSatisfy
      (· ∈ binaryAffineCanonicalPairedRequests (prepare a) tape) := by
  unfold binaryAffineCanonicalPairedReedSolomonCheckOnTape binaryAffineCanonicalPairedRequests
  refine queriesSatisfy_binaryAffineCheckOnTape _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact (queriesSatisfy_reedSolomonEncodedOracleCheckOnTapePaired _ _ _ _ _ _ _ _).mono
      fun _ hq => List.mem_append_left _ hq
  · exact (queriesSatisfy_reedSolomonEncodedOracleCheckOnTapePaired _ _ _ _ _ _ _ _).mono
      fun _ hq => List.mem_append_right _ (List.mem_append_left _ hq)
  · exact fun _ hq => List.mem_append_right _ (List.mem_append_right _ hq)

/-- The request list uses at most 128 entries per Reed–Solomon pair, two common point
queries and one entry per label slot. -/
theorem length_binaryAffineCanonicalPairedRequests_le (p : BinaryAffineVerifierInput)
    (tape : List Bool) :
    (binaryAffineCanonicalPairedRequests p tape).length ≤ p.slots.length + 258 := by
  simp only [binaryAffineCanonicalPairedRequests, List.length_append,
    BinaryAffineVerifierInput.length_comparisonRequests, reedSolomonTapeSubcheck]
  let tail := (canonicalPreparation p).modulusTail
  have hlabel := length_reedSolomonEncodedPairedRequests_le
    (Op := PairedChannel) (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))
    tail.length (BinaryField.powerMulTable (tail ++ [true]))
    (canonicalBasisWords p) (tape.take (canonicalPreparation p).labelingWidth)
  have hquotient := length_reedSolomonEncodedPairedRequests_le
    (Op := PairedChannel) (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) tail.length (BinaryField.powerMulTable (tail ++ [true]))
    (canonicalBasisWords p) (tape.take (canonicalPreparation p).quotientWidth)
  change _ + (_ + (p.slots.length + 2)) ≤ _
  dsimp only [tail] at hlabel hquotient
  omega

end Cslib.PCP
