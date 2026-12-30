/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
public import DSA.NearLinear.ReedSolomonLeafCheck
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM

private abbrev encodedPathPlan (width : ℕ) (table : List (List (List Bool)))
    (path : ReedSolomonEncodedPath) : ReedSolomonLeafRequestPlan :=
  ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis

/-- Compile the fixed tape's terminal query and routing plan without reading any replies. -/
def reedSolomonEncodedOnTapePlan (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) : ReedSolomonLeafRequestPlan :=
  encodedPathPlan width table ((replayReedSolomonEncodedPath width table parent).run tape).1

private theorem width_reedSolomonEncodedOnTapePlan (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    (reedSolomonEncodedOnTapePlan width table parent tape).width = width :=
  ReedSolomonLeafRequestPlan.width_ofPathFrames width table _ _

/-- The terminal predicate needs at most 64 evaluation rows for any tape. -/
theorem length_rows_reedSolomonEncodedOnTapePlan_le (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    (reedSolomonEncodedOnTapePlan width table parent tape).rows.length ≤ 64 :=
  ReedSolomonLeafRequestPlan.length_rows_ofPathFrames_le width table _ _

open ComputableInPolyTime in
private theorem computableInPolyTime_powerShiftWord {I : Type} {enc : I ↪ List Bool}
    {width : I → ℕ} {table : I → List (List (List Bool))} {exponent : I → ℕ}
    (hwidth : ComputableInPolyTime width enc encUnary)
    (htable : ComputableInPolyTime table enc BinaryField.encTable)
    (hexponent : ComputableInPolyTime exponent enc encNat) :
    ComputableInPolyTime (fun p => powerShiftWord (width p.1.1) (table p.1.1)
      (exponent p.1.1) p.1.2 p.2) (encProd (encProd enc encBits) encBits) encBits := by
  have hinput := fst' (fst' (id' (encIn := encProd (encProd enc encBits) encBits)))
  have htab := htable.comp hinput
  have hpow := BinaryField.powerWordBinary_polyTime htab (snd' (fst' id')) (hexponent.comp hinput)
  have hmul := BinaryField.computableInPolyTime_fieldMul' htab hpow (snd' id')
  exact bitsTakeWithInput hmul (hwidth.comp hinput)

private def routeLeafRequests {Op : Type} (inputChannel proofChannel : Op)
    (plan : ReedSolomonLeafRequestPlan) : List (Op × List Bool) :=
  plan.requests.map fun q => (if q.1 then proofChannel else inputChannel, q.2)

/-- Route a prepared leaf's original and shifted requests to their respective channels. -/
def ReedSolomonLeafRequestPlan.pairedRequests {Op : Type} (plan : ReedSolomonLeafRequestPlan)
    (inputChannel proofChannel shiftedProofChannel : Op) : List (Op × List Bool) :=
  routeLeafRequests inputChannel proofChannel plan ++
    routeLeafRequests inputChannel shiftedProofChannel plan

open ComputableInPolyTime in
/-- Routing the leaf plan uses polynomial time in its encoded request list. -/
theorem ReedSolomonLeafRequestPlan.computableInPolyTime_pairedRequests {Op : Type}
    (encOp : Op ↪ List Bool) (inputChannel proofChannel shiftedProofChannel : Op) :
    ComputableInPolyTime
      (fun p : ReedSolomonLeafRequestPlan =>
        p.pairedRequests inputChannel proofChannel shiftedProofChannel)
      ReedSolomonLeafRequestPlan.enc (encList (encProd encOp encBits)) := by
  have hroute (channel : Op) :
      ComputableInPolyTime (routeLeafRequests inputChannel channel) ReedSolomonLeafRequestPlan.enc
        (encList (encProd encOp encBits)) :=
    (map ((ComputableInPolyTime.ite (fst encBool encBits)
      (const channel) (const inputChannel)).prod (snd encBool encBits))).comp
        (ReedSolomonLeafRequestPlan.enc_requests_polyTime id')
  exact listAppend' (hroute proofChannel) (hroute shiftedProofChannel)

/-- The requests of both fixed-tape Reed–Solomon tests, in original-test then shifted-test
order. It includes the shifted requests even when the original test rejects. -/
def reedSolomonEncodedPairedRequests {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    List (Op × List Bool) :=
  (reedSolomonEncodedOnTapePlan width table parent tape).pairedRequests
    inputChannel proofChannel shiftedProofChannel

/-- Routing the prepared leaf gives the original ordered requests of the two tape tests. -/
theorem reedSolomonEncodedPairedRequests_eq_pairedRequests {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    reedSolomonEncodedPairedRequests inputChannel proofChannel shiftedProofChannel
        width table parent tape =
      (reedSolomonEncodedOnTapePlan width table parent tape).pairedRequests
        inputChannel proofChannel shiftedProofChannel := by
  rw [reedSolomonEncodedPairedRequests]

private theorem queriesSatisfy_checkEncodedOnTapeWithTransform {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (transform : List Bool → List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).QueriesSatisfy (· ∈ routeLeafRequests inputChannel proofChannel
        (encodedPathPlan width table
          ((replayReedSolomonEncodedPath width table parent).run tape).1)) := by
  unfold checkEncodedOnTapeWithTransform reedSolomonEncodedOracleCheckOnTape checkEncodedPath
  refine ProbOracleComp.QueriesSatisfy.simulate (queriesSatisfy_reedSolomonLeafOracleCheck _ _) ?_
  rintro ⟨tag, address⟩ hq
  have hm : (if tag then proofChannel else inputChannel, address) ∈
      routeLeafRequests inputChannel proofChannel _ := List.mem_map_of_mem hq
  cases tag <;> simp only [routedReedSolomonReply, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hm))
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hm)

/-- The paired fixed-tape tests only query the listed addresses, independently of replies. -/
theorem queriesSatisfy_reedSolomonEncodedOracleCheckOnTapePaired {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) :
    (reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel shiftedProofChannel
      width table parent tape exponent).QueriesSatisfy
      (· ∈ reedSolomonEncodedPairedRequests inputChannel proofChannel shiftedProofChannel
        width table parent tape) := by
  unfold reedSolomonEncodedOracleCheckOnTapePaired reedSolomonEncodedPairedRequests
    ReedSolomonLeafRequestPlan.pairedRequests
    reedSolomonEncodedOracleCheckOnTapeWithChannels reedSolomonEncodedOracleCheckOnTapeShifted
  refine OracleComp.QueriesSatisfy.bind
    ((queriesSatisfy_checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent
      tape (fun _ r => r)).mono fun _ hq => List.mem_append_left _ hq) ?_
  intro accept
  cases accept
  · exact OracleComp.QueriesSatisfy.pure _
  · exact (queriesSatisfy_checkEncodedOnTapeWithTransform inputChannel shiftedProofChannel width
      table parent tape (powerShiftWord width table exponent)).mono fun _ hq =>
        List.mem_append_right _ hq

/-- Each test contributes at most 64 requests, even for malformed inputs. -/
theorem length_reedSolomonEncodedPairedRequests_le {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    (reedSolomonEncodedPairedRequests inputChannel proofChannel shiftedProofChannel
      width table parent tape).length ≤ 128 := by
  let path := ((replayReedSolomonEncodedPath width table parent).run tape).1
  have h := ReedSolomonLeafRequestPlan.length_requests_ofPathFrames_le
    width table path.frames path.basis
  simpa only [reedSolomonEncodedPairedRequests, ReedSolomonLeafRequestPlan.pairedRequests,
    reedSolomonEncodedOnTapePlan, routeLeafRequests, List.length_append, List.length_map] using
    Nat.add_le_add h h

private theorem run_checkEncodedOnTapeWithTransform_take {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (transform : List Bool → List Bool → List Bool)
    (reply : Op × List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure ((reply q).take width)) =
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure (reply q)) := by
  simp only [run_checkEncodedOnTapeWithTransform, List.take_take, min_self]

/-- Both fixed-tape tests use only the supplied width of each reply. -/
theorem run_reedSolomonEncodedOracleCheckOnTapePaired_take {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) (reply : Op × List Bool → List Bool) :
    let check := reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel
      shiftedProofChannel width table parent tape exponent
    check.run (fun q => pure ((reply q).take width)) = check.run (fun q => pure (reply q)) := by
  simp only [reedSolomonEncodedOracleCheckOnTapePaired, ProbOracleComp.run_bind,
    reedSolomonEncodedOracleCheckOnTapeWithChannels, run_checkEncodedOnTapeWithTransform_take]
  congr 1
  funext accepts
  cases accepts
  · rfl
  · exact run_checkEncodedOnTapeWithTransform_take inputChannel shiftedProofChannel width
      table parent tape (powerShiftWord width table exponent) reply

private def routedLeafDecision {Op : Type} (inputChannel proofChannel : Op)
    (table : List (List (List Bool))) (plan : ReedSolomonLeafRequestPlan)
    (transform : List Bool → List Bool → List Bool) (reply : Op × List Bool → List Bool) : Bool :=
  reedSolomonLeafCheck table plan.width (plan.assemble (plan.requests.map fun q =>
    if q.1 then (reply (proofChannel, q.2)).take plan.width
    else transform q.2 ((reply (inputChannel, q.2)).take plan.width)))

/-- Evaluate the original and shifted Reed–Solomon checks on fixed replies using only the
precomputed leaf plan, multiplication table and shift exponent. -/
def reedSolomonPairedLeafDecision {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (table : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (exponent : ℕ)
    (reply : Op × List Bool → List Bool) : Bool :=
  routedLeafDecision inputChannel proofChannel table plan (fun _ word => word) reply &&
    routedLeafDecision inputChannel shiftedProofChannel table plan
      (powerShiftWord plan.width table exponent) reply

open ComputableInPolyTime in
private theorem computableInPolyTime_routedLeafDecision {I Op : Type} {enc : I ↪ List Bool}
    {encOp : Op ↪ List Bool} (inputChannel proofChannel : Op)
    {table : I → List (List (List Bool))} {plan : I → ReedSolomonLeafRequestPlan}
    {transform : I → List Bool → List Bool → List Bool}
    {reply : I → Op × List Bool → List Bool}
    (htable : ComputableInPolyTime table enc BinaryField.encTable)
    (hplan : ComputableInPolyTime plan enc ReedSolomonLeafRequestPlan.enc)
    (htransform : ComputableInPolyTime (fun p => transform p.1.1 p.1.2 p.2)
      (encProd (encProd enc encBits) encBits) encBits)
    (hreply : ComputableInPolyTime (fun p => reply p.1 p.2)
      (encProd enc (encProd encOp encBits)) encBits) :
    ComputableInPolyTime (fun a => routedLeafDecision inputChannel proofChannel
      (table a) (plan a) (transform a) (reply a)) enc encBool := by
  let encRequest := encProd encBool encBits
  have hwidth := ReedSolomonLeafRequestPlan.enc_width_polyTime hplan
  have hread (op : Op) : ComputableInPolyTime
      (fun p : I × (Bool × List Bool) =>
        (reply p.1 (op, p.2.2)).take (plan p.1).width) (encProd enc encRequest) encBits :=
    bitsTakeWithInput
      (hreply.comp ((fst enc encRequest).prod ((const op).prod (snd enc encRequest).snd')))
      (hwidth.comp (fst enc encRequest))
  have hviews : ComputableInPolyTime
      (fun a => (plan a).requests.map fun q =>
        if q.1 then (reply a (proofChannel, q.2)).take (plan a).width
        else transform a q.2 ((reply a (inputChannel, q.2)).take (plan a).width))
      enc (encList encBits) :=
    mapWith (ComputableInPolyTime.ite (snd enc encRequest).fst' (hread proofChannel)
      (htransform.comp (((fst enc encRequest).prod (snd enc encRequest).snd').prod
        (hread inputChannel)))) id' (ReedSolomonLeafRequestPlan.enc_requests_polyTime hplan)
  exact computableInPolyTime_reedSolomonLeafCheck htable hwidth
    (ReedSolomonLeafRequestPlan.computableInPolyTime_assemble.comp (hplan.prod hviews))

open ComputableInPolyTime in
/-- Evaluate the two prepared leaf tests in polynomial time when replies are obtained
from an encoded polynomial-time lookup. -/
theorem computableInPolyTime_reedSolomonPairedLeafDecision {I Op : Type}
    {enc : I ↪ List Bool} {encOp : Op ↪ List Bool}
    (inputChannel proofChannel shiftedProofChannel : Op)
    {table : I → List (List (List Bool))} {plan : I → ReedSolomonLeafRequestPlan}
    {exponent : I → ℕ} {reply : I → Op × List Bool → List Bool}
    (htable : ComputableInPolyTime table enc BinaryField.encTable)
    (hplan : ComputableInPolyTime plan enc ReedSolomonLeafRequestPlan.enc)
    (hexponent : ComputableInPolyTime exponent enc encNat)
    (hreply : ComputableInPolyTime (fun p => reply p.1 p.2)
      (encProd enc (encProd encOp encBits)) encBits) :
    ComputableInPolyTime (fun a => reedSolomonPairedLeafDecision inputChannel proofChannel
      shiftedProofChannel (table a) (plan a) (exponent a) (reply a)) enc encBool := by
  have hwidth := ReedSolomonLeafRequestPlan.enc_width_polyTime hplan
  exact bool_and' (computableInPolyTime_routedLeafDecision inputChannel proofChannel
    htable hplan (snd _ _) hreply)
    (computableInPolyTime_routedLeafDecision inputChannel shiftedProofChannel htable hplan
      (computableInPolyTime_powerShiftWord hwidth htable hexponent) hreply)

private theorem run_reedSolomonEncodedOracleCheckOnTape_eq_assemble (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (reply : Bool × List Bool → List Bool) :
    let plan := reedSolomonEncodedOnTapePlan width table parent tape
    (reedSolomonEncodedOracleCheckOnTape width table parent tape).run (fun q => pure (reply q)) =
      pure (reedSolomonLeafCheck table plan.width (plan.assemble (plan.requests.map reply))) :=
  run_reedSolomonLeafOracleCheck_eq_assemble table _ reply

private theorem run_checkEncodedOnTapeWithTransform_eq_pure {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (transform : List Bool → List Bool → List Bool)
    (reply : Op × List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure (reply q)) =
      pure (routedLeafDecision inputChannel proofChannel table
        (reedSolomonEncodedOnTapePlan width table parent tape) transform reply) := by
  simp only [run_checkEncodedOnTapeWithTransform,
    run_reedSolomonEncodedOracleCheckOnTape_eq_assemble, routedLeafDecision,
    width_reedSolomonEncodedOnTapePlan]

/-- With fixed oracle replies, the paired check returns the decision of the tape's
precomputed leaf plan. This holds for arbitrary tables, tapes and reply lengths. -/
theorem run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) (reply : Op × List Bool → List Bool) :
    (reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel
      shiftedProofChannel width table parent tape exponent).run (fun q => pure (reply q)) =
      pure (reedSolomonPairedLeafDecision inputChannel proofChannel shiftedProofChannel table
        (reedSolomonEncodedOnTapePlan width table parent tape) exponent reply) := by
  simp only [reedSolomonEncodedOracleCheckOnTapePaired,
    reedSolomonEncodedOracleCheckOnTapeWithChannels, ProbOracleComp.run_bind,
    run_checkEncodedOnTapeWithTransform_eq_pure, pure_bind, reedSolomonPairedLeafDecision,
    width_reedSolomonEncodedOnTapePlan]
  cases routedLeafDecision inputChannel proofChannel table
    (reedSolomonEncodedOnTapePlan width table parent tape) (fun _ word => word) reply
  · rfl
  · exact run_checkEncodedOnTapeWithTransform_eq_pure inputChannel shiftedProofChannel
      width table parent tape (powerShiftWord width table exponent) reply

private theorem computableInPolyTime_encodedPathPlan {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {path : γ → ReedSolomonEncodedPath}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hpath : ComputableInPolyTime path input ReedSolomonEncodedPath.enc) :
    ComputableInPolyTime (fun x => encodedPathPlan (width x) (table x) (path x))
      input ReedSolomonLeafRequestPlan.enc :=
  ReedSolomonLeafRequestPlan.computableInPolyTime_ofPathFrames hwidth htable
      (ReedSolomonEncodedPath.enc_frames_polyTime hpath)
      (ReedSolomonEncodedPath.enc_basis_polyTime hpath)

/-- Computing the leaf plan takes polynomial time in the encoded width, table, basis and tape. -/
theorem computableInPolyTime_reedSolomonEncodedOnTapePlan {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => reedSolomonEncodedOnTapePlan (width x) (table x)
      (parent x) (tape x)) input ReedSolomonLeafRequestPlan.enc :=
  computableInPolyTime_encodedPathPlan hwidth htable
    (computableInPolyTime_replayReedSolomonEncodedPath hwidth htable hparent htape).fst'

end Cslib.PCP
