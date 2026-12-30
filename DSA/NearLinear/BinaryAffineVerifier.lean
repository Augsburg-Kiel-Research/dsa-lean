/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
import all CslibFrontier.Computability.PCP.BinaryAffineVerifier
public import DSA.NearLinear.AffineWordComparison
public import DSA.NearLinear.BinaryEvaluationRuntime

public section

namespace Cslib.PCP

open BinaryField Probability Turing.MultiTapeTM ComputableInPolyTime

/-- Data for testing the two affine comparisons after fixing the tape. -/
structure BinaryAffineTapeComparisons where
  /-- The modulus below its leading one. -/
  modulusTail : List Bool
  /-- The word queried on the comparison and quotient channels. -/
  point : List Bool
  /-- The addresses queried on the label channel, in order. -/
  labels : List (List Bool)
  /-- The terms evaluated on the label replies and point. -/
  terms : List PolynomialTerm
  /-- The value of the vanishing polynomial at the point. -/
  rootFactor : List Bool

namespace BinaryAffineTapeComparisons

/-- The framed modulus, point, label address list and term list, followed by the raw factor. -/
enc_structure enc : BinaryAffineTapeComparisons where
  modulusTail : encBits, point : encBits, labels : (encList encBits),
  terms : (encList PolynomialTerm.enc), rootFactor : encBits

/-- The two point requests and the ordered labeling requests in the prepared comparisons. -/
def requests {Op : Type} (p : BinaryAffineTapeComparisons)
    (labelChannel comparisonChannel quotientChannel : Op) : List (Op × List Bool) :=
  (comparisonChannel, p.point) :: (quotientChannel, p.point) ::
    p.labels.map fun addr => (labelChannel, addr)

/-- Reading the prepared comparison requests takes polynomial time. -/
theorem computableInPolyTime_requests {Op : Type} (encOp : Op ↪ List Bool)
    (labelChannel comparisonChannel quotientChannel : Op) :
    ComputableInPolyTime
      (fun p : BinaryAffineTapeComparisons =>
        p.requests labelChannel comparisonChannel quotientChannel)
      enc (encList (encProd encOp encBits)) := by
  have hpoint := enc_point_polyTime id'
  exact ((const comparisonChannel).prod hpoint).cons'
    (((const quotientChannel).prod hpoint).cons'
      ((map ((const labelChannel).prod id')).comp (enc_labels_polyTime id')))

/-- Test the fixed-tape product and consistency comparisons on the supplied replies. -/
def decision {Op : Type} (p : BinaryAffineTapeComparisons)
    (labelChannel comparisonChannel quotientChannel : Op)
    (reply : Op × List Bool → List Bool) : Bool :=
  let word := reply (comparisonChannel, p.point)
  let width := p.modulusTail.length
  let table := powerMulTable (p.modulusTail ++ [true])
  let comparison : AffineWordComparison := ⟨p.modulusTail, table, [], p.terms, p.point⟩
  BinaryEvaluationInput.productDecisionWithFactor p.modulusTail p.rootFactor (word.take width)
      ((reply (quotientChannel, p.point)).take width) &&
    comparison.agrees (p.labels.map fun addr => (reply (labelChannel, addr)).take width)
      (word.take table.length)

/-- The prepared comparisons run in time polynomial in the framed plan and the encoded
inputs to a polynomial-time reply function. -/
theorem computableInPolyTime_decision {I Op : Type} {input : I ↪ List Bool}
    {encOp : Op ↪ List Bool} (labelChannel comparisonChannel quotientChannel : Op)
    {p : I → BinaryAffineTapeComparisons} {reply : I → Op × List Bool → List Bool}
    (hp : ComputableInPolyTime p input enc)
    (hreply : ComputableInPolyTime (fun t => reply t.1 t.2)
      (encProd input (encProd encOp encBits)) encBits) :
    ComputableInPolyTime (fun x => (p x).decision labelChannel comparisonChannel
      quotientChannel (reply x)) input encBool := by
  have htail := enc_modulusTail_polyTime hp
  have hwidth := length_bits.comp htail
  have hpoint := enc_point_polyTime hp
  have hread (op : Op) : ComputableInPolyTime (fun x => reply x (op, (p x).point))
      input encBits :=
    hreply.comp (id'.prod ((const op).prod hpoint))
  have hlabels : ComputableInPolyTime
      (fun x => (p x).labels.map fun addr =>
        (reply x (labelChannel, addr)).take (p x).modulusTail.length)
      input (encList encBits) :=
    mapWith (bitsTakeWithInput
      (hreply.comp ((fst input encBits).prod ((const labelChannel).prod (snd input encBits))))
      (hwidth.comp (fst input encBits))) id' (enc_labels_polyTime hp)
  have := hread comparisonChannel
  have := hread quotientChannel
  have := enc_rootFactor_polyTime hp
  have htable := computableInPolyTime_powerMulTable.comp (bitsAppend htail (const [true]))
  have heval := computableInPolyTime_evalPolynomialWords htable (enc_terms_polyTime hp)
    (listAppend' hlabels (hpoint.cons' (const [])))
  simp only [decision, AffineWordComparison.agrees_eq]
  realize_ppt

end BinaryAffineTapeComparisons

namespace BinaryAffineVerifierInput

/-- Specialize the affine query addresses and the vanishing polynomial to one tape. -/
def tapeComparisons (p : BinaryAffineVerifierInput) (tape : List Bool) :
    BinaryAffineTapeComparisons :=
  let evalInput := p.evaluationInput tape
  ⟨p.modulusTail, evalInput.address,
    p.slots.map (·.address p.modulusTail evalInput.address), p.terms, evalInput.rootFactor⟩

/-- The comparison plan keeps the input's modulus and prepared term list. -/
theorem tapeComparisons_field_and_terms (p : BinaryAffineVerifierInput) (tape : List Bool) :
    (p.tapeComparisons tape).modulusTail = p.modulusTail ∧
      (p.tapeComparisons tape).terms = p.terms := by
  rw [tapeComparisons]
  exact ⟨rfl, rfl⟩

/-- The prepared comparisons charge for the field width, the label addresses and the
term list. The number of roots does not enter this size. -/
theorem length_enc_tapeComparisons (p : BinaryAffineVerifierInput) (tape : List Bool) :
    (BinaryAffineTapeComparisons.enc (p.tapeComparisons tape)).length =
      5 * p.modulusTail.length + 4 +
        2 * (p.slots.length * (2 * p.modulusTail.length + 1)) +
        2 * (encList PolynomialTerm.enc p.terms).length := by
  have hlabels : (encList encBits (p.slots.map
      (·.address p.modulusTail (p.evaluationInput tape).address))).length =
      p.slots.length * (2 * p.modulusTail.length + 1) := by
    rw [length_encList_of_forall encBits _ (k := p.modulusTail.length), List.length_map]
    intro addr ha
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp ha
    exact AffineLabelSlot.length_address slot _ _
  simp only [tapeComparisons, BinaryAffineTapeComparisons.enc_apply,
    BinaryAffineTapeComparisons.encFields, length_encProd, encBits_apply,
    BinaryEvaluationInput.length_address, BinaryEvaluationInput.length_rootFactor, hlabels]
  simp only [evaluationInput]
  omega

/-- Preparing the comparison data takes polynomial time in the encoded affine input and tape. -/
theorem computableInPolyTime_tapeComparisons {I : Type} {input : I ↪ List Bool}
    {p : I → BinaryAffineVerifierInput} {tape : I → List Bool}
    (hp : ComputableInPolyTime p input enc) (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => (p x).tapeComparisons (tape x)) input
      BinaryAffineTapeComparisons.enc := by
  have htail := enc_modulusTail_polyTime hp
  have heval : ComputableInPolyTime (fun x => (p x).evaluationInput (tape x))
      input BinaryEvaluationInput.enc :=
    BinaryEvaluationInput.enc_mk_polyTime htail (enc_pointWidth_polyTime hp)
      (enc_roots_polyTime hp) htape
  have hpoint := BinaryEvaluationInput.computableInPolyTime_address.comp heval
  have hlabels := mapWith (AffineLabelSlot.computableInPolyTime_address
    (snd input AffineLabelSlot.enc) (htail.comp (fst input AffineLabelSlot.enc))
    (hpoint.comp (fst input AffineLabelSlot.enc))) id' (enc_slots_polyTime hp)
  exact BinaryAffineTapeComparisons.enc_mk_polyTime htail hpoint hlabels
    (enc_terms_polyTime hp) (BinaryEvaluationInput.computableInPolyTime_rootFactor.comp heval)

/-- The comparison and quotient addresses at the tape's field point, followed by the
label addresses in slot order. Both comparisons share the comparison address. -/
def comparisonRequests {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool) :
    List (Op × List Bool) :=
  let point := (p.evaluationInput tape).address
  (comparisonChannel, point) :: (quotientChannel, point) ::
    p.slots.map (fun slot => (labelChannel, slot.address p.modulusTail point))

/-- Precomputation preserves the ordered list of comparison requests. -/
theorem tapeComparisons_requests {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool) :
    (p.tapeComparisons tape).requests labelChannel comparisonChannel quotientChannel =
      p.comparisonRequests labelChannel comparisonChannel quotientChannel tape := by
  simp only [tapeComparisons, BinaryAffineTapeComparisons.requests, comparisonRequests,
    List.map_map, Function.comp_def]

/-- The ordered requests are independent of the constraint terms. -/
theorem comparisonRequests_set_terms {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (terms : List PolynomialTerm) :
    ({p with terms := terms} : BinaryAffineVerifierInput).comparisonRequests
        labelChannel comparisonChannel quotientChannel tape =
      p.comparisonRequests labelChannel comparisonChannel quotientChannel tape := by
  simp only [comparisonRequests, evaluationInput]

/-- The comparison list contains two point reads and one entry for each label slot. -/
theorem length_comparisonRequests {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool) :
    (p.comparisonRequests labelChannel comparisonChannel quotientChannel tape).length =
      p.slots.length + 2 := by
  simp only [comparisonRequests, List.length_cons, List.length_map]

/-- Evaluate the affine and vanishing comparisons using fixed replies, gated by the supplied
labeling and quotient verdicts. -/
def decision {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (acceptsLabeling acceptsQuotient : Bool) (reply : Op × List Bool → List Bool) : Bool :=
  let evalInput := p.evaluationInput tape
  let comparison := p.comparisonInput tape
  let word := reply (comparisonChannel, evalInput.address)
  acceptsLabeling && acceptsQuotient &&
    evalInput.productDecision (word.take evalInput.modulusTail.length)
      ((reply (quotientChannel, evalInput.address)).take evalInput.modulusTail.length) &&
    comparison.agrees
      (comparison.slots.map fun slot =>
        (reply (labelChannel, slot.address comparison.modulusTail comparison.point)).take
          comparison.modulusTail.length)
      (word.take comparison.table.length)

/-- Replacing the constraint terms preserves the decision if the new terms agree on every
label tuple at the selected field point. -/
theorem decision_congr_terms {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (acceptsLabeling acceptsQuotient : Bool) (reply : Op × List Bool → List Bool)
    (terms : List PolynomialTerm)
    (hterms : ∀ labels : List (List Bool), labels.length = p.slots.length →
      let table := powerMulTable (p.modulusTail ++ [true])
      let values := labels ++ [(⟨p.modulusTail, p.pointWidth, p.roots, tape⟩ :
        BinaryEvaluationInput).address]
      evalPolynomialWords table terms values = evalPolynomialWords table p.terms values) :
    ({p with terms := terms} : BinaryAffineVerifierInput).decision labelChannel comparisonChannel
      quotientChannel tape acceptsLabeling acceptsQuotient reply =
      p.decision labelChannel comparisonChannel quotientChannel tape
        acceptsLabeling acceptsQuotient reply := by
  simp only [decision, comparisonInput, evaluationInput, AffineWordComparison.agrees_eq]
  rw [hterms _ (List.length_map _)]

/-- The two precomputed comparisons and the two supplied subcheck verdicts give the
original fixed-tape decision. -/
theorem decision_eq_tapeComparisons {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (acceptsLabeling acceptsQuotient : Bool) (reply : Op × List Bool → List Bool) :
    p.decision labelChannel comparisonChannel quotientChannel tape
      acceptsLabeling acceptsQuotient reply =
      (acceptsLabeling && acceptsQuotient &&
        (p.tapeComparisons tape).decision labelChannel comparisonChannel quotientChannel
          reply) := by
  simp only [decision, tapeComparisons, BinaryAffineTapeComparisons.decision, comparisonInput,
    evaluationInput, BinaryEvaluationInput.productDecision_eq_rootFactor,
    AffineWordComparison.agrees_eq, List.map_map, Function.comp_def, Bool.and_assoc]

end BinaryAffineVerifierInput

section

variable {Op α : Type} (labelChannel comparisonChannel quotientChannel : Op)
  (prepare : α → BinaryAffineVerifierInput)
  (checkLabeling checkQuotient : α × List Bool → FunctionOracleComp Op Bool)

/-- If the two supplied checks return fixed verdicts, the full affine check returns the
Boolean decision computed from those verdicts and the fixed replies. -/
theorem run_binaryAffineCheckOnTape_eq_pure (a : α) (tape : List Bool)
    (reply : Op × List Bool → List Bool) (acceptsLabeling acceptsQuotient : Bool)
    (hlabel : (checkLabeling (a, tape.take (prepare a).labelingWidth)).run
      (fun q => pure (reply q)) = pure acceptsLabeling)
    (hquotient : (checkQuotient (a, tape.take (prepare a).quotientWidth)).run
      (fun q => pure (reply q)) = pure acceptsQuotient) :
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).run (fun q => pure (reply q)) =
      pure ((prepare a).decision labelChannel comparisonChannel quotientChannel tape
        acceptsLabeling acceptsQuotient reply) := by
  simp only [binaryAffineCheckOnTape, ProbOracleComp.run_bind, hlabel, pure_bind]
  cases acceptsLabeling
  · rfl
  · have hvanishing :=
      ((prepare a).evaluationInput tape).run_checkVanishing_eq_pure comparisonChannel
        quotientChannel (checkQuotient (a, tape.take (prepare a).quotientWidth)) reply
        acceptsQuotient hquotient
    simp only [ite_true, ProbOracleComp.run_bind, hvanishing, pure_bind]
    cases acceptsQuotient
    · rfl
    · simp only [Bool.true_and, BinaryAffineVerifierInput.decision]
      split
      · rename_i h
        rw [h, Bool.true_and]
        exact ((prepare a).comparisonInput tape).run_check_eq_pure labelChannel
          comparisonChannel reply
      · rename_i h
        simp only [Bool.eq_false_iff.mpr h, Bool.false_and, ProbOracleComp.run_pure]

/-- On a fixed tape the checker uses the supplied subcheck addresses and the comparison
requests computed from that same tape. -/
theorem queriesSatisfy_binaryAffineCheckOnTape (a : α) (tape : List Bool)
    {allowed : Op × List Bool → Prop}
    (hlabel : (checkLabeling (a, tape.take (prepare a).labelingWidth)).QueriesSatisfy allowed)
    (hquotient : (checkQuotient (a, tape.take (prepare a).quotientWidth)).QueriesSatisfy allowed)
    (hcomparison : ∀ q ∈ (prepare a).comparisonRequests labelChannel comparisonChannel
      quotientChannel tape, allowed q) :
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).QueriesSatisfy allowed := by
  let p := prepare a
  dsimp only [binaryAffineCheckOnTape]
  refine hlabel.bind fun acceptsLabeling => ?_
  cases acceptsLabeling
  · exact OracleComp.QueriesSatisfy.pure _
  · have hword : allowed (comparisonChannel, (p.evaluationInput tape).address) :=
      hcomparison _ List.mem_cons_self
    have hpoint : allowed (quotientChannel, (p.evaluationInput tape).address) :=
      hcomparison _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ((p.evaluationInput tape).queriesSatisfy_checkVanishing comparisonChannel
      quotientChannel hquotient hword hpoint).bind fun acceptsVanishing => ?_
    cases acceptsVanishing
    · exact OracleComp.QueriesSatisfy.pure _
    · exact (p.comparisonInput tape).queriesSatisfy_check labelChannel comparisonChannel
        (fun slot hs => hcomparison _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem hs)))) hword

/-- The fixed-tape affine checks preserve the verdict under reply truncation at the modulus
width, provided both supplied subchecks also preserve it on their tape prefixes. -/
theorem run_binaryAffineCheckOnTape_take (a : α) (tape : List Bool)
    (reply : Op × List Bool → List Bool)
    (hlabel : let c := checkLabeling (a, tape.take (prepare a).labelingWidth)
      c.run (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
        c.run (fun q => pure (reply q)))
    (hquotient : let c := checkQuotient (a, tape.take (prepare a).quotientWidth)
      c.run (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
        c.run (fun q => pure (reply q))) :
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).run
      (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).run (fun q => pure (reply q)) := by
  simp only [binaryAffineCheckOnTape, ProbOracleComp.run_bind, hlabel]
  congr 1
  funext acceptsLabeling
  cases acceptsLabeling
  · rfl
  · have hvanishing :=
      ((prepare a).evaluationInput tape).run_checkVanishing_take comparisonChannel quotientChannel
        (checkQuotient (a, tape.take (prepare a).quotientWidth)) reply hquotient
    simp only [ite_true, ProbOracleComp.run_bind]
    refine congrArg₂ (· >>= ·) hvanishing ?_
    funext acceptsVanishing
    cases acceptsVanishing
    · rfl
    · exact ((prepare a).comparisonInput tape).run_check_take labelChannel comparisonChannel
        (by simp [BinaryAffineVerifierInput.comparisonInput, powerMulTable]) reply

end

end Cslib.PCP
